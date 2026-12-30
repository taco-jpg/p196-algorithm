function buildSmall60Decomposition(input){
 const {U}=new Function(input.engine+input.parser+"return{U};")();
 const P=(x,n,total)=>x+".2".repeat(n)+(n===total-1?"":".1");
 const cp=(x,n)=>P(x,n,9),rp=(x,n)=>P(x,n,12);
 function ports(name,idx,next,helper,columns,maps,lows,backs,fProof){
  const vals=helper==="narrow_five_current_ports"?[7,15,10,2,0,1,1,0,0,0,1,1]:[3,7,15,11,0,0,1,1,1,0,0,0];
  const terms=["k","j","c","b"].map(v=>v+" "+idx).concat(["k","j","c","b"].map(v=>"carry "+v+" "+next),["k","j","c","b"].map(v=>"backCarry "+v+" (N+1) "+next));
  let out="  have "+name+" :\n      "+terms.map((t,n)=>t+"="+vals[n]).join(" ∧ ")+" := by\n";
  out+="    apply "+helper+" "+terms.map(t=>"("+t+")").join(" ")+"\n";
  for(let n=0;n<4;n++){
   const h=columns[n];out+="    · refine ⟨"+[cp(h,0),cp(h,2),cp(h,4),"?_","?_","?_","?_"].join(",")+"⟩\n";
   for(let q=5;q<9;q++){const eq=q<7?lows[n]:backs[n];out+="      · simpa only ["+eq+",Nat.add_zero,Nat.zero_add,Nat.mul_zero,Nat.mul_one] using "+cp(h,q)+"\n";}
  }
  for(let n=0;n<4;n++)out+="    · simpa only ["+lows[n]+","+backs[n]+(n===3?","+fProof:"")+",Nat.add_zero,Nat.zero_add] using "+maps[n]+"\n";
  return out;
 }
 let body="  rcases small_room_indices N i hi hRoom with\n    ⟨hPred,hI,hIPrev,hINext,hILast,hIK,hINK,hILK,hIAK,\n      hNextPos,hLastPos,hAfterPos,hPredNext,hPredTwo,hPredThree⟩\n";
 body+="  have hM := column_constraints m N i hm hI\n  have hMPrevious := column_constraints m N (i-1) hm hIPrev\n  rw [hPred] at hMPrevious\n";
 for(const[v,h]of [["k","K"],["j","J"],["c","C"],["b","B"]])body+="  have h"+h+" := column_constraints "+v+" (N+1) i h"+v+" hIK\n";
 body+="  have hMMap := growing_balance m N i hm hi hI hMG\n  rw [hMK i hI] at hMMap\n";
 for(const[v,h,map]of [["k","K","KJ"],["j","J","JC"],["c","C","CB"],["b","B","BF"]])body+="  have h"+h+"Map := nongrowing_balance "+v+" (N+1) i h"+v+" hIK h"+h+"NG\n  rw [h"+map+" i hIK] at h"+h+"Map\n";
 body+=ports("hCurrentPorts","i","(i+1)","narrow_five_current_ports",["hK","hJ","hC","hB"],["hKMap","hJMap","hCMap","hBMap"],["hLow.1","hLow.2.1","hLow.2.2.1","hLow.2.2.2"],["hBack.1","hBack.2.1","hBack.2.2.1","hBack.2.2.2"],"hF");
 body+="  have hMMatched : m i=3+9*backCarry m N i ∧ carry m (i+1)=backCarry m N i := by\n";
 body+="    apply narrow_four_thirteen_matched (m (i-1)) (carry m (i-1)) (carry m i)\n      (backCarry m N (i-1)) (m i) (carry m (i+1))\n      (backCarry m N i) (backCarry m N (i+1)) hMPrev\n";
 body+="    · exact ⟨"+[1,2,3,4,5,6,7,8].map(n=>cp("hMPrevious",n)).join(",")+"⟩\n";
 body+="    · exact ⟨"+[0,2,3,4,7,8].map(n=>cp("hM",n)).join(",")+"⟩\n";
 body+="    · simpa only [hCurrentPorts.1] using hMMap\n";

 body+="  have hMNext := column_constraints m N (i+1) hm hINext\n";
 for(const[v,h]of [["k","K"],["j","J"],["c","C"],["b","B"]])body+="  have h"+h+"Next := column_constraints "+v+" (N+1) (i+1) h"+v+" hINK\n";
 body+="  have hMGNext := growing_balance m N (i+1) hm hNextPos hINext hMG\n  rw [hMK (i+1) hINext,hPredNext] at hMGNext\n";
 for(const[v,h,map]of [["k","K","KJ"],["j","J","JC"],["c","C","CB"],["b","B","BF"]])body+="  have h"+h+"GNext := nongrowing_balance "+v+" (N+1) (i+1) h"+v+" hINK h"+h+"NG\n  rw [h"+map+" (i+1) hINK] at h"+h+"GNext\n";
 body+=ports("hNextPorts","(i+1)","(i+2)","narrow_two_next_ports",["hKNext","hJNext","hCNext","hBNext"],["hKGNext","hJGNext","hCGNext","hBGNext"],[4,5,6,7].map(n=>rp("hCurrentPorts",n)),[8,9,10,11].map(n=>rp("hCurrentPorts",n)),"hNextF");
 body+="  have hMNextMatched : m (i+1)=9*backCarry m N (i+1) ∧\n      carry m (i+2)=backCarry m N (i+1) := by\n";
 body+="    apply narrow_following_matched_zero (m i) (carry m (i+1)) (backCarry m N i)\n      (m (i+1)) (carry m (i+2)) (backCarry m N (i+1)) (backCarry m N (i+2)) hMMatched\n";
 body+="    · exact ⟨"+[2,3,4,7,8].map(n=>cp("hMNext",n)).join(",")+"⟩\n    · simpa only [hNextPorts.1] using hMGNext\n";
 body+="  have hMNextBound : m (i+1)≤0+9*backCarry m N (i+1) := by\n    simpa only [Nat.zero_add] using (Nat.le_of_eq hMNextMatched.1)\n";
 body+="  have hKLastBound : k (i+2)+backCarry m N (i+1)≤10 :=\n    OlderHighAdjacentBounds.growing_next_bound_of_matched_previous\n      m k N (i+1) 0 hm hMG (hMK (i+1+1) hILast) hILast hMNextBound\n";
 body+="  have hLowLast : carry k (i+2)=0 ∧ carry j (i+2)=0 ∧ carry c (i+2)=1 :=\n    ⟨"+[4,5,6].map(n=>rp("hNextPorts",n)).join(",")+"⟩\n";
 body+="  have hBackLast : backCarry k (N+1) (i+2)=1 ∧\n      backCarry j (N+1) (i+2)=0 ∧ backCarry c (N+1) (i+2)=0 :=\n    ⟨"+[8,9,10].map(n=>rp("hNextPorts",n)).join(",")+"⟩\n";
 body+="  have hLast := ThreeNongrowingHighZeroZeroBound.three_nongrowing_high_zero_zero_bound\n    k j c b (N+1) (i+2) hk hj hc hILK hKNG hJNG hCNG\n    (hKJ (i+2) hILK) (hJC (i+2) hILK) (hCB (i+2) hILK)\n    (narrow_last_bound (k (i+2)) (backCarry m N (i+1)) hKLastBound) hLowLast hBackLast\n";
 body+="  have hMPreviousZero := narrow_previous_zero (k (i+2)) (m (i+1))\n    (backCarry m N (i+1)) hLast.1 hKLastBound hMNextMatched.1\n";
 body+="  have hMLowLast : carry m (i+2)=0 := hMNextMatched.2.trans hMPreviousZero.2\n";
 body+="  have hMAtLast := column_constraints m N (i+2) hm hILast\n  have hKAtLast := column_constraints k (N+1) (i+2) hk hILK\n";
 body+="  have hMGLast := growing_balance m N (i+2) hm hLastPos hILast hMG\n  rw [hMK (i+2) hILast,hPredTwo] at hMGLast\n";
 body+="  have hMGLastSmall : 10+10*carry m (i+3)=m (i+2)+backCarry m N (i+2) := by\n    simpa only [hLast.1,hMPreviousZero.1,hMPreviousZero.2,hMLowLast,Nat.add_zero] using hMGLast\n";
 body+="  have hMNine := narrow_matched_ten (m (i+2)) (carry m (i+3))\n    (backCarry m N (i+2)) (backCarry m N (i+3))\n    hMAtLast.1 hMAtLast.2.2.2.1 hMGLastSmall hMAtLast.2.2.2.2.2.2.2.2\n";
 body+="  have hKGLast := nongrowing_balance k (N+1) (i+2) hk hILK hKNG\n  rw [hKJ (i+2) hILK] at hKGLast\n";

 body+="  have hJZero : j (i+2)=0 := by\n    apply Classical.byContradiction\n    intro hNotZero\n    have hJOne := narrow_bounded_nonzero_one (j (i+2)) hLast.2.1 hNotZero\n";
 body+="    have hKBackAfter : backCarry k (N+1) (i+3)=1 := by\n      apply narrow_ten_one_back (carry k (i+3)) (backCarry k (N+1) (i+3))\n      · exact hKAtLast.2.2.2.2.1\n      · simpa only [hJOne,hLast.1,hLowLast.1,hBackLast.1,Nat.add_zero] using hKGLast\n";
 body+="    have hMAtLastBound : m (i+2)≤0+9*backCarry m N (i+2) := by\n      simpa only [hMNine.1,hMNine.2.2] using (Nat.le_refl 9)\n";
 body+="    have hKAfterBound : k (i+3)+backCarry m N (i+2)≤10 :=\n      OlderHighAdjacentBounds.growing_next_bound_of_matched_previous\n        m k N (i+2) 0 hm hMG (hMK (i+2+1) hRoom) hRoom hMAtLastBound\n";
 body+="    have hKAfter := column_constraints k (N+1) (i+3) hk hIAK\n";
 body+="    have hKAfterNine : k (i+3)=9 := by\n      apply narrow_nine_from_one_back (k (i+3)) (backCarry m N (i+2))\n        (backCarry k (N+1) (i+3+1)) hMNine.2.2 hKAfterBound hKAfter.2.2.2.2.1\n      simpa only [hKBackAfter,Nat.mul_one] using hKAfter.2.2.2.2.2.2.2.1\n";
 body+="    have hMAfter := column_constraints m N (i+3) hm hRoom\n    have hMGAfter := growing_balance m N (i+3) hm hAfterPos hRoom hMG\n    rw [hMK (i+3) hRoom,hPredThree] at hMGAfter\n";
 body+="    have hMGAfterSmall : 9+10*(carry m (i+4)+1)=m (i+3)+9+backCarry m N (i+3) := by\n      simpa only [hKAfterNine,hMNine.1,hMNine.2.1,hMNine.2.2,Nat.add_zero] using hMGAfter\n";
 body+="    have hMNormalized := narrow_nine_map (m (i+3)) (carry m (i+4)) (backCarry m N (i+3)) hMGAfterSmall\n";
 body+="    have hMAfterNine := narrow_matched_ten (m (i+3)) (carry m (i+4))\n      (backCarry m N (i+3)) (backCarry m N (i+3+1))\n      hMAfter.1 hMAfter.2.2.2.1 hMNormalized hMAfter.2.2.2.2.2.2.2.2\n";
 body+="    exact GrowingMatchedNineFiniteRay.growing_matched_nine_ray_impossible\n      m k N (i+3) hm hk hMG hMK hRoom\n      hMAfterNine.1 hKAfterNine hMNine.2.1 hMAfterNine.2.2 hKBackAfter\n";
 for(const[v,h]of [["j","J"],["c","C"],["b","B"]])body+="  have h"+h+"AtLast := column_constraints "+v+" (N+1) (i+2) h"+v+" hILK\n";
 for(const[v,h,map]of [["j","J","JC"],["c","C","CB"],["b","B","BF"]])body+="  have h"+h+"GLast := nongrowing_balance "+v+" (N+1) (i+2) h"+v+" hILK h"+h+"NG\n  rw [h"+map+" (i+2) hILK] at h"+h+"GLast\n";
 body+="  have hCOne : c (i+2)≤1 := by\n    apply narrow_zero_output (c (i+2)) (carry j (i+3)) (backCarry j (N+1) (i+3)) hJAtLast.2.2.2.2.1\n    simpa only [hJZero,hLowLast.2.1,hBackLast.2.1,Nat.mul_zero,Nat.add_zero,Nat.zero_add] using hJGLast\n";
 body+="  have hBBounds : 1≤b (i+2) ∧ b (i+2)≤4 := by\n    apply narrow_one_output (c (i+2)) (b (i+2)) (carry c (i+3)) (backCarry c (N+1) (i+3)) hCOne hCAtLast.2.2.2.2.1\n    · simpa only [hLowLast.2.2] using hCAtLast.2.2.2.2.2.1\n    · simpa only [hLowLast.2.2,hBackLast.2.2,Nat.add_zero] using hCGLast\n";
 body+="  have hFBounds : 3≤f (i+2) ∧ f (i+2)≤10 := by\n    apply narrow_four_output (b (i+2)) (f (i+2)) (carry b (i+3)) (backCarry b (N+1) (i+3)) hBBounds hBAtLast.2.2.2.2.1\n";
 body+="    · simpa only ["+rp("hNextPorts",7)+"] using hBAtLast.2.2.2.2.2.1\n";
 body+="    · simpa only ["+rp("hNextPorts",7)+","+rp("hNextPorts",11)+",Nat.add_zero] using hBGLast\n";
 body+="  exact ⟨⟨hMPreviousZero.1,hMPreviousZero.2,hMLowLast,hMNine.1,hMNine.2.2,\n    hLast.1,hJZero,hCOne,hBBounds.1,hBBounds.2,hFBounds.1,hFBounds.2⟩,hNextPorts.2.2.2.2⟩\n";

 const coreName="high_seventeen_one_five_two_small_core",oldCore=U.decl(input.source,coreName);
 const cut=oldCore.indexOf(":= by");if(cut<0)throw Error("core proof marker");
 const newCore=oldCore.slice(0,cut)+":= by\n"+body;
 const oldNote="No added hypothesis or arithmetic argument.\n";
 const newNote=oldNote+"Native RSS repair: arithmetic is isolated in13 pure-Nat helpers; both full30 public statements 和 the imported audit are unchanged. Empty native logs do not identify a stalled declaration.\n";
 if(!input.source.includes(oldNote))throw Error("note marker");
 const source=input.source.replace(oldCore,input.helpers+"\n"+newCore).replace(oldNote,newNote);
 const inverse=source.replace(input.helpers+"\n"+newCore,oldCore).replace(newNote,oldNote);
 if(inverse!==input.source)throw Error("whole inverse");
 const endpoints=["high_seventeen_one_five_two_small","high_seventeen_one_five_two_small_ports"];
 for(const name of endpoints)if(U.decl(source,name)!==U.decl(input.source,name))throw Error("public declaration changed");
 if(/\bomega\b/.test(body))throw Error("broad core omega remains");
 const privates=["back_bit","growing_balance","nongrowing_balance","column_constraints","narrow_matched_ten","narrow_nine_map"];
 for(const name of privates)if(U.decl(source,name)!==U.decl(input.source,name))throw Error("old private changed "+name);
 return {source,audit:input.audit,body,delta:{schema:"p196-small60-decomposition-exact-delta-v1",old_core:oldCore,new_core:newCore,inserted_helpers:input.helpers,old_note:oldNote,new_note:newNote,whole_inverse:true,public_declarations_literal:true,audit_literal:true,old_private_declarations_literal:privates,arities:[30,30],new_helper_count:13,core_omega:0,failed_source:input.source_pin,failed_actual:input.failure_pin,room:"i+3<N unchanged; no additional caller hypothesis",native:0},endpoints:endpoints.map(name=>{const s=U.signature(source,name);return{name,arity:s.names.length,arguments:s.names,header:s.header,return_type:s.returnType};})};
}

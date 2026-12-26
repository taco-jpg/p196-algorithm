function buildZ6Finite(data, shared, originals) {
  const files={...originals}, partitions=[], treeRecords=[], includeRecords=[];
  const list=q=>"["+q.join(",")+"]";
  const rows=qs=>"["+qs.map(list).join(",")+"]";
  function tree(qs){if(!qs.length)return".empty";const m=Math.floor(qs.length/2);return"(.node "+tree(qs.slice(0,m))+" "+list(qs[m])+" "+tree(qs.slice(m+1))+")";}
  const opts="set_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 12000000\nset_option maxRecDepth 100000\n\n";
  const imports=ns=>ns.map(x=>"import P196.W20ScalarT240."+x).join("\n")+"\n\n";
  const mk=(mod,ns,deps,body,extraOpen="")=>imports(deps)+"namespace W20ScalarT240."+ns+"\nopen ExceptionalPrefix PrefixWindow45 PrefixTreeMembership Terminal20TwelfthSixGuards"+extraOpen+"\n"+opts+body+"end W20ScalarT240."+ns+"\n";
  const guardTerms=[
    "decide (headDigit q ∈ headDomain s)",
    "(if s=27 then decide (q.getD 6 0≠10) else true)",
    "(if s=36 then ((decide (q.getD 4 0=15) && decide (q.getD 5 0=15)) && decide (q.getD 6 0=0)) else true)"
  ];
  const lateTerms=[
    "(if s=37 then decide (q.take 6=[12,11,4,7,12,6]) else true)",
    "(if s=45 then decide (q.take 4=[4,5,12,14]) else true)",
    "(if s=49 then decide (q.take 3∈[[10,8,8],[10,8,9]]) else true)",
    "(if s=53 then decide (q.getD 2 0≠6) else true)",
    "(if 45≤s ∧ s≤53 then decide (q.take (profileWidth s)∈Terminal53.terminalDomain s) else true)",
    "(if s=53 then decide ((q.getD 1 0,q.getD 2 0)∈Terminal53CarryDomain.pairDomain) else true)",
    "(if s=53 then decide (CyclicPrefixPhysical.cyclicPrefixChainB 12 53 (q.take 5)=true) else true)"
  ];
  const and=ts=>ts.slice(1).reduce((a,b)=>"("+a+" && "+b+")",ts[0]);
  files["Terminal20TwelfthSixGuards.lean.txt"]=imports(["PrefixTreeMembership","HeadDomains","Terminal53Finite","Terminal53CarryDomain","CyclicPrefixPortTransport"])+"namespace W20ScalarT240.Terminal20TwelfthSixGuards\nopen ExceptionalPrefix PrefixWindow45 PrefixTreeMembership\n"+opts+"def shortGuard (s : Nat) (q : List Nat) : Bool :=\n  "+and(guardTerms)+"\n\ndef lateGuard (s : Nat) (q : List Nat) : Bool :=\n  "+and([...guardTerms,...lateTerms])+"\n\nend W20ScalarT240.Terminal20TwelfthSixGuards\n";
  const specs=[
    {key:"short",base:"Terminal21TwelfthSixShort",ns:"Terminal21TwelfthSixShortLevels",prefix:"s",guard:"shortGuard",stages:data.first_cover.stages},
    {key:"long",base:"Terminal21TwelfthSixLong",ns:"Terminal21TwelfthSixLongLevels",prefix:"l",guard:"lateGuard",stages:data.second_cover.stages},
    {key:"third",base:"Terminal21TwelfthSixThird",ns:"Terminal21TwelfthSixThirdLevels",prefix:"t",guard:"lateGuard",stages:data.third_cover.stages.filter(x=>x.phase<=36)},
    {key:"shared",base:"Terminal36TwelfthOneTwoSix",ns:"Terminal36TwelfthOneTwoSixLevels",prefix:"shared",guard:"lateGuard",stages:shared.stages}
  ];
  for(const sp of specs){
    for(const st of sp.stages){
      const m=sp.base+"Tree"+st.phase;
      const body="def "+sp.prefix+"Tree"+st.phase+" : PrefixTree := "+tree(st.states)+"\ndef "+sp.prefix+"At"+st.phase+" : List (List Nat) := members "+sp.prefix+"Tree"+st.phase+"\n\n";
      files[m+".lean.txt"]=mk(m,sp.ns,["Terminal20TwelfthSixGuards"],body);
      treeRecords.push({cover:sp.key,phase:st.phase,module:m,namespace:sp.ns,tree:sp.prefix+"Tree"+st.phase,at:sp.prefix+"At"+st.phase,rows:st.states});
    }
    const phaseMods=[];
    for(let n=0;n<sp.stages.length-1;n++){
      const st=sp.stages[n],phase=st.phase,parts=[];
      if(sp.stages[n+1].phase!==phase+1||!st.states.length)throw Error("noncontiguous source "+sp.key+phase);
      for(let start=0;start<st.states.length;start+=8)parts.push({name:"part"+String(parts.length).padStart(3,"0"),start,count:Math.min(8,st.states.length-start),rows:st.states.slice(start,start+8)});
      const mod=sp.base+"Step"+phase,name=sp.key+"Step"+phase;phaseMods.push(mod);
      let body="";
      for(const p of parts)body+="private def "+p.name+" : List (List Nat) := "+rows(p.rows)+"\nprivate theorem "+p.name+"_step :\n    treeStepClaim "+phase+" "+p.name+" "+sp.prefix+"Tree"+(phase+1)+" ("+sp.guard+" "+(phase+1)+") := by\n  unfold treeStepClaim\n  decide +kernel\n\n";
      body+="theorem "+name+" : treeStepClaim "+phase+" "+sp.prefix+"At"+phase+" "+sp.prefix+"Tree"+(phase+1)+" ("+sp.guard+" "+(phase+1)+") := by\n";
      if(parts.length===1)body+="  exact "+parts[0].name+"_step\n";
      else{
        const part=parts.slice(0,-1).reduceRight((tail,p)=>p.name+" ++ ("+tail+")",parts.at(-1).name);
        const conj=parts.slice(0,-1).reduceRight((tail,p)=>"⟨"+p.name+"_step c, "+tail+"⟩",parts.at(-1).name+"_step c");
        body+="  have partition : "+sp.prefix+"At"+phase+" = "+part+" := by rfl\n  rw [partition]\n  intro c\n  simp only [List.all_append, Bool.and_eq_true]\n  exact "+conj+"\n";
      }
      body+="\n#print axioms "+name+"\n";
      files[mod+".lean.txt"]=mk(mod,mod,[sp.base+"Tree"+phase,sp.base+"Tree"+(phase+1)],body," "+sp.ns);
      partitions.push({cover:sp.key,phase,module:mod,source_count:st.states.length,parts});
    }
    const end=sp.stages.at(-1).phase,mod=sp.base+"To"+end+"Support";
    let body="";
    for(const st of sp.stages.slice(0,-1)){const name=sp.key+"Step"+st.phase;body+="theorem "+name+" : treeStepClaim "+st.phase+" "+sp.prefix+"At"+st.phase+" "+sp.prefix+"Tree"+(st.phase+1)+" ("+sp.guard+" "+(st.phase+1)+") :=\n  "+sp.base+"Step"+st.phase+"."+name+"\n\n";}
    for(const st of sp.stages.slice(0,-1))body+="#print axioms "+sp.key+"Step"+st.phase+"\n";
    files[mod+".lean.txt"]=mk(mod,mod,phaseMods,body," "+sp.ns);
  }
  let seed="def goodLong : List (List Nat) := "+rows(data.good_long)+"\n\n";
  seed+="theorem seedShort : ∀ w : Fin 19,\n    w.val∈[6,7,8,9,10,11,12,13,14,15,16] → w.val∉goodShort →\n    contains (core21 ++ [w.val]) sTree21=true := by\n  decide +kernel\n\n";
  seed+="private theorem seedLongChecked :\n    longSeeds.all (fun q => decide (q∉goodLong → contains q lTree21=true))=true := by\n  decide +kernel\n\ntheorem seedLong (q : List Nat) (hq : q∈longSeeds) (hbad : q∉goodLong) :\n    contains q lTree21=true := by\n  exact (of_decide_eq_true (List.all_eq_true.mp seedLongChecked q hq)) hbad\n\n";
  seed+="private theorem seedThirdChecked : ∀ r : Fin 19,\n    goodLong.all (fun q => contains (q ++ [r.val]) tTree21)=true := by\n  decide +kernel\n\ntheorem seedThird (q : List Nat) (hq : q∈goodLong) (r : Fin 19) :\n    contains (q ++ [r.val]) tTree21=true := by\n  exact List.all_eq_true.mp (seedThirdChecked r) q hq\n\n#print axioms seedShort\n#print axioms seedLong\n#print axioms seedThird\n";
  files["Terminal21TwelfthSixSeedSupport.lean.txt"]=mk("Terminal21TwelfthSixSeedSupport","Terminal21TwelfthSixSeedSupport",["Terminal20TwelveTwelfthSixSupport","Terminal21TwelfthSixShortTree21","Terminal21TwelfthSixLongTree21","Terminal21TwelfthSixThirdTree21"],seed," Terminal20TwelveTwelfthSixSupport Terminal21TwelfthSixShortLevels Terminal21TwelfthSixLongLevels Terminal21TwelfthSixThirdLevels");
  const sharedRows=shared.stages[0].states;
  let branch="";
  for(const [digit,label]of[[1,"One"],[2,"Two"],[6,"Six"]]){
    const map=shared.phase36_membership_maps.find(x=>x.digit===digit),qs=map.indices.map(i=>sharedRows[i]);
    if(qs.some(x=>!x))throw Error("shared map");
    if(digit===6&&JSON.stringify(qs)!==JSON.stringify(data.third_cover.stages.find(s=>s.phase===36).states))throw Error("six map");
    const pieces=[];
    for(let i=0;i<qs.length;i+=8)pieces.push({name:"branch"+label+"Part"+String(pieces.length).padStart(3,"0"),start:i,rows:qs.slice(i,i+8)});
    for(const p of pieces)branch+="private def "+p.name+" : List (List Nat) := "+rows(p.rows)+"\nprivate theorem "+p.name+"_contains :\n    "+p.name+".all (fun q => contains q sharedTree36)=true := by\n  decide +kernel\n\n";
    const name="branch"+label+"36";
    branch+="def "+name+" : List (List Nat) := "+rows(qs)+"\n\n";
    const append=pieces.slice(0,-1).reduceRight((tail,p)=>p.name+" ++ ("+tail+")",pieces.at(-1).name);
    const conj=pieces.slice(0,-1).reduceRight((tail,p)=>"⟨"+p.name+"_contains, "+tail+"⟩",pieces.at(-1).name+"_contains");
    branch+="theorem branch"+label+"IntoShared (q : List Nat) (hq : q∈"+name+") : q∈sharedAt36 := by\n  have all : "+name+".all (fun q => contains q sharedTree36)=true := by\n    have partition : "+name+" = "+append+" := by rfl\n    rw [partition]\n    simp only [List.all_append, Bool.and_eq_true]\n    exact "+conj+"\n  exact contains_mem q sharedTree36 (List.all_eq_true.mp all q hq)\n\n#print axioms branch"+label+"IntoShared\n\n";
    includeRecords.push({digit,module:"Terminal36TwelfthOneTwoSixBranches",name,indices:map.indices,rows:qs,parts:pieces});
  }
  files["Terminal36TwelfthOneTwoSixBranches.lean.txt"]=mk("Terminal36TwelfthOneTwoSixBranches","Terminal36TwelfthOneTwoSixLevels",["Terminal36TwelfthOneTwoSixTree36"],branch);
  files["Terminal21TwelfthSixThirdToShared.lean.txt"]=mk("Terminal21TwelfthSixThirdToShared","Terminal21TwelfthSixThirdToShared",["Terminal21TwelfthSixThirdTree36","Terminal36TwelfthOneTwoSixBranches"],
    "theorem third36_eq_branchSix : tAt36=branchSix36 := by\n  rfl\n\n#print axioms third36_eq_branchSix\n"," Terminal21TwelfthSixThirdLevels Terminal36TwelfthOneTwoSixLevels");
  files["Terminal36TwelfthOneTwoSixFinalCover.lean.txt"]=mk("Terminal36TwelfthOneTwoSixFinalCover","Terminal36TwelfthOneTwoSixFinalCover",["Terminal36TwelfthOneTwoSixTree53","Terminal20TwelfthOneTwoSixBoundary"],
    "theorem final_cover_eq : sharedAt53=Terminal20TwelfthOneTwoSixBoundary.at53 := by\n  rfl\n\n#print axioms final_cover_eq\n"," Terminal36TwelfthOneTwoSixLevels");
  return{files,partitions,treeRecords,includeRecords,guardSpecs:{short:guardTerms,late:[...guardTerms,...lateTerms]},specs:specs.map(({stages,...s})=>({...s,start:stages[0].phase,end:stages.at(-1).phase}))};
}

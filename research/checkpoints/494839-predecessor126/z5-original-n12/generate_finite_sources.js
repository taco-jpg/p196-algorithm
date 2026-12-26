function buildZ5Finite(data, scalarSupport) {
  const specs=[
    {key:"first_cover",label:"First",prefix:"f",end:36,initial:12},
    {key:"second_cover",label:"Second",prefix:"s",end:36,initial:13},
    {key:"third_cover",label:"Third",prefix:"t",end:45,initial:14}
  ];
  const files={"Terminal20TwelveTwelfthFiveSupport.lean.txt":scalarSupport},partitions=[],treeRecords=[];
  const list=q=>"["+q.join(",")+"]";
  function tree(xs){if(!xs.length)return".empty";const mid=Math.floor(xs.length/2);return"(.node "+tree(xs.slice(0,mid))+" "+list(xs[mid])+" "+tree(xs.slice(mid+1))+")";}
  const guardTerms=[
    "decide (headDigit q ∈ headDomain s)",
    "(if s=27 then decide (q.getD 6 0≠10) else true)",
    "(if s=36 then ((decide (q.getD 4 0=15) && decide (q.getD 5 0=15)) && decide (q.getD 6 0=0)) else true)",
    "(if s=37 then decide (q.take 6=[12,11,4,7,12,6]) else true)",
    "(if s=45 then decide (q.take 4=[4,5,12,14]) else true)"
  ];
  const expression=guardTerms.slice(1).reduce((a,b)=>"("+a+" && "+b+")",guardTerms[0]);
  for(const spec of specs){
    const {label,prefix,end,initial}=spec,stages=data[spec.key].stages,guard=label.toLowerCase()+"Guard";
    if(stages[0].phase!==21||stages.at(-1).phase!==end||stages.at(-1).states.length!==0)throw Error("saved endpoints");
    if(stages.some((s,i)=>s.phase!==21+i||s.states.some(q=>q.length!==initial-Math.floor((s.phase-21)/4))))throw Error("saved coordinate lengths");
    const levels="Terminal21TwelfthFive"+label+"Levels";
    let text="import P196.W20ScalarT240.PrefixTreeMembership\nimport P196.W20ScalarT240.HeadDomains\nimport P196.W20ScalarT240.Terminal20TwelveTwelfthFiveSupport\n\nnamespace W20ScalarT240."+levels+"\nopen ExceptionalPrefix PrefixWindow45 PrefixTreeMembership\nopen Terminal20TwelveTwelfthFiveSupport\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 12000000\nset_option maxRecDepth 100000\n\ndef "+guard+" (s : Nat) (q : List Nat) : Bool :=\n  "+expression+"\n\n";
    for(const s of stages){text+="def "+prefix+"Tree"+s.phase+" : PrefixTree := "+tree(s.states)+"\n";text+="def "+prefix+"At"+s.phase+" : List (List Nat) := members "+prefix+"Tree"+s.phase+"\n\n";treeRecords.push({cover:label.toLowerCase(),phase:s.phase,rows:s.states.length,row_length:initial-Math.floor((s.phase-21)/4),tree:prefix+"Tree"+s.phase});}
    if(label==="First")text+="theorem seedFirst : ∀ w : Fin 19,\n    w.val∈[5,6,7,8,9,10,11,12,13,14,15] → w.val≠9 →\n    contains (core21 ++ [w.val]) fTree21=true := by\n  decide +kernel\n\n#print axioms seedFirst\n";
    else if(label==="Second")text+="theorem seedSecond : ∀ r : Fin 19,\n    r.val∈[3,4,5,6,7,8,9,10,11,12,13,14] → r.val≠4 → r.val≠9 →\n    contains (core21 ++ [9,r.val]) sTree21=true := by\n  decide +kernel\n\n#print axioms seedSecond\n";
    else text+="theorem seedThird : ∀ r : Fin 19, ∀ s : Fin 19,\n    r.val∈[4,9] → contains (core21 ++ [9,r.val,s.val]) tTree21=true := by\n  decide +kernel\n\n#print axioms seedThird\n";
    files[levels+".lean.txt"]=text+"end W20ScalarT240."+levels+"\n";
    const phaseModules=[];
    for(let phase=21;phase<end;phase++){
      const source=stages[phase-21].states,parts=[];
      for(let start=0;start<source.length;start+=8)parts.push({name:"part"+String(parts.length).padStart(3,"0"),start,count:Math.min(8,source.length-start),rows:source.slice(start,start+8)});
      if(!parts.length)throw Error("empty interior source");
      const mod="Terminal21TwelfthFive"+label+"Step"+phase;phaseModules.push(mod);
      let out="import P196.W20ScalarT240."+levels+"\n\nnamespace W20ScalarT240."+mod+"\nopen ExceptionalPrefix PrefixWindow45 PrefixTreeMembership\nopen "+levels+"\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 12000000\nset_option maxRecDepth 100000\n\n";
      for(const p of parts){out+="private def "+p.name+" : List (List Nat) := ["+p.rows.map(list).join(",")+"]\n";out+="private theorem "+p.name+"_step :\n    treeStepClaim "+phase+" "+p.name+" "+prefix+"Tree"+(phase+1)+" ("+guard+" "+(phase+1)+") := by\n  unfold treeStepClaim\n  decide +kernel\n\n";}
      const name=label.toLowerCase()+"Step"+phase;
      out+="theorem "+name+" : treeStepClaim "+phase+" "+prefix+"At"+phase+" "+prefix+"Tree"+(phase+1)+" ("+guard+" "+(phase+1)+") := by\n";
      if(parts.length===1)out+="  exact "+parts[0].name+"_step\n";
      else{
        const partition=parts.slice(0,-1).reduceRight((tail,p)=>p.name+" ++ ("+tail+")",parts.at(-1).name);
        const conjunction=parts.slice(0,-1).reduceRight((tail,p)=>"⟨"+p.name+"_step c, "+tail+"⟩",parts.at(-1).name+"_step c");
        out+="  have partition : "+prefix+"At"+phase+" = "+partition+" := by rfl\n  rw [partition]\n  intro c\n  simp only [List.all_append, Bool.and_eq_true]\n  exact "+conjunction+"\n";
      }
      files[mod+".lean.txt"]=out+"\n#print axioms "+name+"\nend W20ScalarT240."+mod+"\n";
      partitions.push({cover:label.toLowerCase(),phase,source_count:source.length,parts});
    }
    const aggregate="Terminal21TwelfthFive"+label+"To"+end+"Support";
    let out=phaseModules.map(mod=>"import P196.W20ScalarT240."+mod).join("\n")+"\n\nnamespace W20ScalarT240."+aggregate+"\nopen PrefixTreeMembership "+levels+"\nset_option autoImplicit false\nset_option Elab.async false\n\n";
    for(let phase=21;phase<end;phase++){const name=label.toLowerCase()+"Step"+phase;out+="theorem "+name+" : treeStepClaim "+phase+" "+prefix+"At"+phase+" "+prefix+"Tree"+(phase+1)+" ("+guard+" "+(phase+1)+") :=\n  Terminal21TwelfthFive"+label+"Step"+phase+"."+name+"\n\n";}
    for(let phase=21;phase<end;phase++)out+="#print axioms "+label.toLowerCase()+"Step"+phase+"\n";
    files[aggregate+".lean.txt"]=out+"end W20ScalarT240."+aggregate+"\n";
  }
  return {files,partitions,treeRecords,specs};
}

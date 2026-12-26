function buildZ9Finite(data,supportText){
 const literal=q=>"["+q.join(",")+"]";function tree(xs){if(!xs.length)return".empty";const m=Math.floor(xs.length/2);return"(.node "+tree(xs.slice(0,m))+" "+literal(xs[m])+" "+tree(xs.slice(m+1))+")";}
 const files={"Terminal20TwelveTwelfthNineSupport.lean.txt":supportText},partitions=[],guards={};
 for(const[key,label,end]of[["first_cover","Short",36],["second_cover","Long",53]]){
  const stages=data[key].stages,p=label==="Short"?"s":"l",levels="Terminal21TwelfthNine"+label+"Levels",guard=label.toLowerCase()+"Guard";
  if(stages.length!==end-20||stages[0].phase!==21||stages.at(-1).phase!==end||stages.at(-1).states.length!==0)throw Error("Coverage endpoint");
  const terms=["decide (headDigit q ∈ headDomain s)","(if s=22 then decide (q.getD 10 0=9) else true)","(if s=27 then decide (q.getD 6 0≠10) else true)","(if s=36 then ((decide (q.getD 4 0=15) && decide (q.getD 5 0=15)) && decide (q.getD 6 0=0)) else true)"];
  if(label==="Long")terms.push("(if s=37 then decide (q.take 6=[12,11,4,7,12,6]) else true)","(if s=45 then decide (q.take 4=[4,5,12,14]) else true)","(if s=53 then cyclicPrefixChainB 12 53 (q.take 5) else true)");
  const expr=terms.slice(1).reduce((a,b)=>"("+a+" && "+b+")",terms[0]);guards[label]={terms,expression:expr};
  let t="import P196.W20ScalarT240.PrefixTreeMembership\nimport P196.W20ScalarT240.HeadDomains\nimport P196.W20ScalarT240.CyclicPrefixPhysical\nimport P196.W20ScalarT240.Terminal20TwelveTwelfthNineSupport\n\nnamespace W20ScalarT240."+levels+"\nopen ExceptionalPrefix PrefixWindow45 PrefixTreeMembership CyclicPrefixPhysical\nopen Terminal20TwelveTwelfthNineSupport\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 12000000\nset_option maxRecDepth 100000\n\ndef "+guard+" (s : Nat) (q : List Nat) : Bool :=\n  "+expr+"\n\n";
  for(const st of stages)t+="def "+p+"Tree"+st.phase+" : PrefixTree := "+tree(st.states)+"\ndef "+p+"At"+st.phase+" : List (List Nat) := members "+p+"Tree"+st.phase+"\n\n";
  if(label==="Short")t+="theorem seedShort : ∀ w : Fin 19, w.val∉goodShort →\n    contains (core21 ++ [w.val]) sTree21=true := by\n  decide +kernel\n\n#print axioms seedShort\n";
  else t+="theorem seedLong : longSeeds.all (fun q => contains q lTree21)=true := by\n  decide +kernel\n\n#print axioms seedLong\n";
  files[levels+".lean.txt"]=t+"end W20ScalarT240."+levels+"\n";
  const phaseModules=[];for(let s=21;s<end;s++){const source=stages.find(x=>x.phase===s).states,parts=[];for(let i=0;i<source.length;i+=8)parts.push({name:"part"+String(parts.length).padStart(3,"0"),start:i,count:Math.min(8,source.length-i),rows:source.slice(i,i+8)});if(!parts.length)throw Error("Empty intermediate stage");const mod="Terminal21TwelfthNine"+label+"Step"+s,name=label.toLowerCase()+"Step"+s;phaseModules.push(mod);
   let f="import P196.W20ScalarT240."+levels+"\n\nnamespace W20ScalarT240."+mod+"\nopen ExceptionalPrefix PrefixWindow45 PrefixTreeMembership\nopen "+levels+"\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 12000000\nset_option maxRecDepth 100000\n\n";
   for(const part of parts)f+="private def "+part.name+" : List (List Nat) := ["+part.rows.map(literal).join(",")+"]\nprivate theorem "+part.name+"_step :\n    treeStepClaim "+s+" "+part.name+" "+p+"Tree"+(s+1)+" ("+guard+" "+(s+1)+") := by\n  unfold treeStepClaim\n  decide +kernel\n\n";
   f+="theorem "+name+" : treeStepClaim "+s+" "+p+"At"+s+" "+p+"Tree"+(s+1)+" ("+guard+" "+(s+1)+") := by\n";
   if(parts.length===1)f+="  exact "+parts[0].name+"_step\n";else{const joined=parts.slice(0,-1).reduceRight((tail,x)=>x.name+" ++ ("+tail+")",parts.at(-1).name),proof=parts.slice(0,-1).reduceRight((tail,x)=>"⟨"+x.name+"_step c, "+tail+"⟩",parts.at(-1).name+"_step c");f+="  have partition : "+p+"At"+s+" = "+joined+" := by rfl\n  rw [partition]\n  intro c\n  simp only [List.all_append, Bool.and_eq_true]\n  exact "+proof+"\n";}
   files[mod+".lean.txt"]=f+"\n#print axioms "+name+"\nend W20ScalarT240."+mod+"\n";partitions.push({cover:label.toLowerCase(),phase:s,source_count:source.length,parts});
  }
  const agg="Terminal21TwelfthNine"+label+"To"+end+"Support";let a=phaseModules.map(x=>"import P196.W20ScalarT240."+x).join("\n")+"\n\nnamespace W20ScalarT240."+agg+"\nopen PrefixTreeMembership "+levels+"\nset_option autoImplicit false\nset_option Elab.async false\n\n";for(let s=21;s<end;s++){const n=label.toLowerCase()+"Step"+s;a+="theorem "+n+" : treeStepClaim "+s+" "+p+"At"+s+" "+p+"Tree"+(s+1)+" ("+guard+" "+(s+1)+") :=\n  Terminal21TwelfthNine"+label+"Step"+s+"."+n+"\n\n";}for(let s=21;s<end;s++)a+="#print axioms "+label.toLowerCase()+"Step"+s+"\n";files[agg+".lean.txt"]=a+"end W20ScalarT240."+agg+"\n";
 }return{files,partitions,guards};
}

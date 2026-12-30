function buildZ7Finite(data, scalarSupport) {
  const buildLevels = function buildLevels(stages,label){
 const prefix=label==="Short"?"s":"l",name="Terminal21TwelfthSeven"+label+"Levels",guard=label.toLowerCase()+"Guard";
 const list=q=>"["+q.join(",")+"]";
 function tree(xs){if(!xs.length)return".empty";const m=Math.floor(xs.length/2);return"(.node "+tree(xs.slice(0,m))+" "+list(xs[m])+" "+tree(xs.slice(m+1))+")";}
 const terms=["decide (headDigit q ∈ headDomain s)","(if s=27 then decide (q.getD 6 0≠10) else true)","(if s=36 then (decide (q.getD 4 0=15) && decide (q.getD 6 0=0)) else true)","(if s=37 then decide (q.take 6=[12,11,4,7,12,6]) else true)","(if s=45 then decide (q.take 4=[4,5,12,14]) else true)"];
 const expr=terms.slice(1).reduce((a,b)=>"("+a+" && "+b+")",terms[0]);
 let text="import P196.W20ScalarT240.PrefixTreeMembership\nimport P196.W20ScalarT240.HeadDomains\nimport P196.W20ScalarT240.Terminal20TwelveTwelfthSevenSupport\n\nnamespace W20ScalarT240."+name+"\nopen ExceptionalPrefix PrefixWindow45 PrefixTreeMembership\nopen Terminal20TwelveTwelfthSevenSupport\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 12000000\nset_option maxRecDepth 100000\n\ndef "+guard+" (s : Nat) (q : List Nat) : Bool :=\n  "+expr+"\n\n";
 for(const s of stages){text+="def "+prefix+"Tree"+s.phase+" : PrefixTree := "+tree(s.states)+"\n";text+="def "+prefix+"At"+s.phase+" : List (List Nat) := members "+prefix+"Tree"+s.phase+"\n\n";}
 if(label==="Short")text+="theorem seedShort : ∀ w : Fin 19,\n    w.val∈[7,8,9,10,11,12,13,14,15,16,17] → w.val≠8 →\n    contains (core21 ++ [w.val]) sTree21=true := by\n  decide +kernel\n\n#print axioms seedShort\n";
 else text+="theorem seedLong : ∀ r : Fin 12,\n    contains (core21 ++ [8,r.val]) lTree21=true := by\n  decide +kernel\n\n#print axioms seedLong\n";
 return {name,text:text+"end W20ScalarT240."+name+"\n"};
};
  const buildSteps = function buildSteps(stages,label){
 const files={},partitions=[],prefix=label==="Short"?"s":"l",levels="Terminal21TwelfthSeven"+label+"Levels",guard=label.toLowerCase()+"Guard",phaseModules=[];
 const list=q=>"["+q.join(",")+"]",end=stages[stages.length-1].phase;
 for(let phase=21;phase<end;phase++){
  const source=stages.find(s=>s.phase===phase).states,parts=[];
  for(let start=0;start<source.length;start+=8)parts.push({name:"part"+String(parts.length).padStart(3,"0"),start,count:Math.min(8,source.length-start),rows:source.slice(start,start+8)});
  const mod="Terminal21TwelfthSeven"+label+"Step"+phase;phaseModules.push(mod);
  let text="import P196.W20ScalarT240."+levels+"\n\nnamespace W20ScalarT240."+mod+"\nopen ExceptionalPrefix PrefixWindow45 PrefixTreeMembership\nopen "+levels+"\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 12000000\nset_option maxRecDepth 100000\n\n";
  for(const p of parts){text+="private def "+p.name+" : List (List Nat) := ["+p.rows.map(list).join(",")+"]\n";text+="private theorem "+p.name+"_step :\n    treeStepClaim "+phase+" "+p.name+" "+prefix+"Tree"+(phase+1)+" ("+guard+" "+(phase+1)+") := by\n  unfold treeStepClaim\n  decide +kernel\n\n";}
  const pname=label.toLowerCase()+"Step"+phase;
  text+="theorem "+pname+" : treeStepClaim "+phase+" "+prefix+"At"+phase+" "+prefix+"Tree"+(phase+1)+" ("+guard+" "+(phase+1)+") := by\n";
  if(parts.length===1)text+="  exact "+parts[0].name+"_step\n";
  else{
   const partition=parts.slice(0,-1).reduceRight((tail,p)=>p.name+" ++ ("+tail+")",parts[parts.length-1].name);
   const conjunction=parts.slice(0,-1).reduceRight((tail,p)=>"⟨"+p.name+"_step c, "+tail+"⟩",parts[parts.length-1].name+"_step c");
   text+="  have partition : "+prefix+"At"+phase+" = "+partition+" := by rfl\n  rw [partition]\n  intro c\n  simp only [List.all_append, Bool.and_eq_true]\n  exact "+conjunction+"\n";
  }
  files[mod+".lean.txt"]=text+"\n#print axioms "+pname+"\nend W20ScalarT240."+mod+"\n";
  partitions.push({cover:label.toLowerCase(),phase,source_count:source.length,parts});
 }
 const aggregate="Terminal21TwelfthSeven"+label+"To"+end+"Support";
 let text=phaseModules.map(m=>"import P196.W20ScalarT240."+m).join("\n")+"\n\nnamespace W20ScalarT240."+aggregate+"\nopen PrefixTreeMembership "+levels+"\nset_option autoImplicit false\nset_option Elab.async false\n\n";
 for(let phase=21;phase<end;phase++){const name=label.toLowerCase()+"Step"+phase;text+="theorem "+name+" : treeStepClaim "+phase+" "+prefix+"At"+phase+" "+prefix+"Tree"+(phase+1)+" ("+guard+" "+(phase+1)+") :=\n  Terminal21TwelfthSeven"+label+"Step"+phase+"."+name+"\n\n";}
 for(let phase=21;phase<end;phase++)text+="#print axioms "+label.toLowerCase()+"Step"+phase+"\n";
 files[aggregate+".lean.txt"]=text+"end W20ScalarT240."+aggregate+"\n";
 return {files,partitions};
};
  const files = {"Terminal20TwelveTwelfthSevenSupport.lean.txt": scalarSupport}, partitions=[];
  for (const [key,label,end] of [["first","Short",36],["second","Long",45]]) {
    const stages=data[key].stages;
    if(stages[0].phase!==21||stages[stages.length-1].phase!==end||stages[stages.length-1].states.length!==0) throw Error("saved endpoint");
    const level=buildLevels(stages,label), steps=buildSteps(stages,label);
    files[level.name+".lean.txt"]=level.text;
    Object.assign(files,steps.files); partitions.push(...steps.partitions);
  }
  return {files,partitions};
}

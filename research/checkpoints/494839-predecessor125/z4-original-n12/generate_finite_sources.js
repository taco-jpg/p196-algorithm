function buildZ4Finite(data,boundaryText){
 const list=q=>"["+q.join(",")+"]";
 function tree(xs){if(!xs.length)return".empty";const m=Math.floor(xs.length/2);return"(.node "+tree(xs.slice(0,m))+" "+list(xs[m])+" "+tree(xs.slice(m+1))+")";}
 const files={"Terminal20TwelfthFourBoundary.lean.txt":boundaryText},partitions=[],guardSpecs={};
 function terms(label,s,q){
  const a=["decide (headDigit "+q+" ∈ headDomain "+s+")",
   "(if "+s+"=27 then decide ("+q+".getD 6 0≠10) else true)",
   "(if "+s+"=36 then ((decide ("+q+".getD 4 0=15) && decide ("+q+".getD 5 0=15)) && decide ("+q+".getD 6 0=0)) else true)"];
  if(label==="Long")a.push(
   "(if "+s+"=37 then decide ("+q+".take 6=[12,11,4,7,12,6]) else true)",
   "(if "+s+"=45 then decide ("+q+".take 4=[4,5,12,14]) else true)",
   "(if "+s+"=49 then decide ("+q+".take 3∈[[10,8,8],[10,8,9]]) else true)",
   "(if "+s+"=53 then decide ("+q+".getD 2 0≠6) else true)",
   "(if 45≤"+s+" ∧ "+s+"≤53 then decide ("+q+".take (profileWidth "+s+")∈Terminal53.terminalDomain "+s+") else true)",
   "(if "+s+"=53 then decide (("+q+".getD 1 0,"+q+".getD 2 0)∈Terminal53CarryDomain.pairDomain) else true)");
  return a;
 }
 for(const [key,label,end]of[["first_bad_cover","Short",36],["second_cover","Long",53]]){
  const stages=data[key].stages,prefix=label==="Short"?"s":"l",levels="Terminal21TwelfthFour"+label+"Levels",guard=label.toLowerCase()+"Guard";
  if(stages[0].phase!==21||stages.at(-1).phase!==end||stages.length!==end-20)throw Error("phase coverage");
  if(label==="Short"&&stages.at(-1).states.length!==0)throw Error("short endpoint");
  if(label==="Long"&&stages.at(-1).states.length!==121)throw Error("long endpoint");
  for(const st of stages){const lens=new Set(st.states.map(q=>q.length));if(lens.size>1)throw Error("mixed crop");for(let i=1;i<st.states.length;i++){const a=st.states[i-1],b=st.states[i];let cmp=0;for(let j=0;j<a.length;j++){if(a[j]!==b[j]){cmp=a[j]-b[j];break;}}if(cmp>=0)throw Error("saved ordering");}}
  const ts=terms(label,"s","q"),expr=ts.slice(1).reduce((a,b)=>"("+a+" && "+b+")",ts[0]);guardSpecs[label]={terms:ts,expression:expr};
  let lv="import P196.W20ScalarT240.PrefixTreeMembership\nimport P196.W20ScalarT240.HeadDomains\nimport P196.W20ScalarT240.Terminal20TwelfthFourBoundary\n";
  if(label==="Long")lv+="import P196.W20ScalarT240.Terminal53Finite\nimport P196.W20ScalarT240.Terminal53CarryDomain\n";
  lv+="\nnamespace W20ScalarT240."+levels+"\nopen ExceptionalPrefix PrefixWindow45 PrefixTreeMembership\nopen Terminal20TwelfthFourBoundary\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 12000000\nset_option maxRecDepth 100000\n\ndef "+guard+" (s : Nat) (q : List Nat) : Bool :=\n  "+expr+"\n\n";
  for(const st of stages)lv+="def "+prefix+"Tree"+st.phase+" : PrefixTree := "+tree(st.states)+"\ndef "+prefix+"At"+st.phase+" : List (List Nat) := members "+prefix+"Tree"+st.phase+"\n\n";
  if(label==="Short")lv+="theorem seedShort : ∀ w : Fin 19,\n    w.val∈[4,5,6,7,8,9,10,11,12,13,14] → w.val∉[10,12,14] →\n    contains (core21 ++ [w.val]) sTree21=true := by\n  decide +kernel\n\n#print axioms seedShort\n";
  else lv+="theorem seedLong : ∀ w r : Fin 19,\n    w.val∈[10,12,14] → contains (core21 ++ [w.val,r.val]) lTree21=true := by\n  decide +kernel\n\ntheorem late_cover_eq : lAt53=Terminal20TwelfthFourBoundary.at53 := by\n  rfl\n\n#print axioms seedLong\n#print axioms late_cover_eq\n";
  files[levels+".lean.txt"]=lv+"end W20ScalarT240."+levels+"\n";
  const phaseModules=[];
  for(let phase=21;phase<end;phase++){
   const source=stages.find(s=>s.phase===phase).states,parts=[];
   for(let start=0;start<source.length;start+=8)parts.push({name:"part"+String(parts.length).padStart(3,"0"),start,count:Math.min(8,source.length-start),rows:source.slice(start,start+8)});
   if(!parts.length)throw Error("unexpected empty source");
   const mod="Terminal21TwelfthFour"+label+"Step"+phase;phaseModules.push(mod);
   let t="import P196.W20ScalarT240."+levels+"\n\nnamespace W20ScalarT240."+mod+"\nopen ExceptionalPrefix PrefixWindow45 PrefixTreeMembership\nopen "+levels+"\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 12000000\nset_option maxRecDepth 100000\n\n";
   for(const p of parts)t+="private def "+p.name+" : List (List Nat) := ["+p.rows.map(list).join(",")+"]\nprivate theorem "+p.name+"_step :\n    treeStepClaim "+phase+" "+p.name+" "+prefix+"Tree"+(phase+1)+" ("+guard+" "+(phase+1)+") := by\n  unfold treeStepClaim\n  decide +kernel\n\n";
   const name=label.toLowerCase()+"Step"+phase;
   t+="theorem "+name+" : treeStepClaim "+phase+" "+prefix+"At"+phase+" "+prefix+"Tree"+(phase+1)+" ("+guard+" "+(phase+1)+") := by\n";
   if(parts.length===1)t+="  exact "+parts[0].name+"_step\n";
   else{
    const part=parts.slice(0,-1).reduceRight((tail,p)=>p.name+" ++ ("+tail+")",parts.at(-1).name);
    const conj=parts.slice(0,-1).reduceRight((tail,p)=>"⟨"+p.name+"_step c, "+tail+"⟩",parts.at(-1).name+"_step c");
    t+="  have partition : "+prefix+"At"+phase+" = "+part+" := by rfl\n  rw [partition]\n  intro c\n  simp only [List.all_append, Bool.and_eq_true]\n  exact "+conj+"\n";
   }
   files[mod+".lean.txt"]=t+"\n#print axioms "+name+"\nend W20ScalarT240."+mod+"\n";
   partitions.push({cover:label.toLowerCase(),phase,source_count:source.length,parts});
  }
  const aggregate="Terminal21TwelfthFour"+label+"To"+end+"Support";
  let at=phaseModules.map(m=>"import P196.W20ScalarT240."+m).join("\n")+"\n\nnamespace W20ScalarT240."+aggregate+"\nopen PrefixTreeMembership "+levels+"\nset_option autoImplicit false\nset_option Elab.async false\n\n";
  for(let phase=21;phase<end;phase++){const name=label.toLowerCase()+"Step"+phase;at+="theorem "+name+" : treeStepClaim "+phase+" "+prefix+"At"+phase+" "+prefix+"Tree"+(phase+1)+" ("+guard+" "+(phase+1)+") :=\n  Terminal21TwelfthFour"+label+"Step"+phase+"."+name+"\n\n";}
  for(let phase=21;phase<end;phase++)at+="#print axioms "+label.toLowerCase()+"Step"+phase+"\n";
  files[aggregate+".lean.txt"]=at+"end W20ScalarT240."+aggregate+"\n";
 }
 return{files,partitions,guardSpecs};
}

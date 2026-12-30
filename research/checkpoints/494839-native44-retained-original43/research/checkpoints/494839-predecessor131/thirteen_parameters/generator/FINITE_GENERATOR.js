function buildThirteenParameterFinite(data){
 const files=[],parts=[],stages=[],root="Terminal22N12ThirteenParameters",ns="W20ScalarT240."+root;
 const list=q=>"["+q.map(x=>Array.isArray(x)?list(x):String(x)).join(",")+"]";
 const tree=qs=>{if(!qs.length)return"(.empty)";const m=Math.floor(qs.length/2);return"(.node "+tree(qs.slice(0,m))+" "+list(qs[m])+" "+tree(qs.slice(m+1))+")";};
 const add=(name,imports,body)=>files.push({path:name+".lean.txt",module:"P196.W20ScalarT240."+name,status:"NOT_INVOKED",text:imports.map(n=>"import P196.W20ScalarT240."+n).join("\n")+"\n\nnamespace "+ns+"\nopen ExceptionalPrefix PrefixWindow45 PrefixTreeMembership\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 12000000\nset_option maxRecDepth 100000\n\n"+body+"\nend "+ns+"\n"});
 add(root+"Guards",["PrefixTreeMembership","HeadDomains"],"def parameterGuard (s : Nat) (q : List Nat) : Bool :=\n  (decide (headDigit q ∈ headDomain s) &&\n    (if s = 27 then decide (q.take 7 = [14,13,6,4,6,5,2]) else true)) &&\n    (if s = 36 then decide (q.getD 4 0 = 13) else true)\n");
 add(root+"Seeds",[root+"Guards"],"def allowedParameters : List (Nat × Nat) := ["+data.allowed_pairs.map(p=>"("+p.join(",")+")").join(",")+"]\n\ndef parameterSeed (V K : Nat) : List Nat :=\n  [18,11,6,13,16,15,9,7,5+(V+K)/10,(V+1)%10+(V+K)%10]\n\ndef badSeeds : List (List Nat) := "+list(data.stages[0].states)+"\n\ntheorem badSeedCover : ∀ V : Fin 19, ∀ K : Fin 2,\n    5 ≤ V.val → V.val ≤ 16 → (V.val = 5 → K.val = 1) →\n    (V.val = 16 → K.val = 0) → (V.val,K.val) ∉ allowedParameters →\n    parameterSeed V.val K.val ∈ badSeeds := by\n  decide +kernel\n\n#print axioms badSeedCover\n");
 for(const st of data.stages.slice(1))add(root+"Tree"+st.phase,[root+"Guards"],"def pTree"+st.phase+" : PrefixTree := "+tree(st.states)+"\n\ndef pAt"+st.phase+" : List (List Nat) := members pTree"+st.phase+"\n");
 for(let i=0;i+1<data.stages.length;i++){
  const a=data.stages[i],b=data.stages[i+1],s=a.phase,src=i===0?"badSeeds":"pAt"+s,srcMod=i===0?root+"Seeds":root+"Tree"+s;
  let body="";const names=[];
  for(let j=0;j<a.states.length;j+=8){const n="part"+String(j/8).padStart(3,"0"),q=a.states.slice(j,j+8);names.push(n);body+="private def "+n+" : List (List Nat) := "+list(q)+"\nprivate theorem "+n+"_step :\n    treeStepClaim "+s+" "+n+" pTree"+b.phase+" (parameterGuard "+b.phase+") := by\n  unfold treeStepClaim\n  decide +kernel\n\n";parts.push({phase:s,name:n,offset:j,rows:q.length});}
  const join=names.reduceRight((a,n)=>a?n+" ++ ("+a+")":n,""),proof=names.reduceRight((a,n)=>a?"⟨"+n+"_step c, "+a+"⟩":n+"_step c","");
  body+="theorem step"+s+" : treeStepClaim "+s+" "+src+" pTree"+b.phase+" (parameterGuard "+b.phase+") := by\n  have partition : "+src+" = "+join+" := by rfl\n  rw [partition]\n  intro c\n  simp only [List.all_append, Bool.and_eq_true]\n  exact "+proof+"\n\n#print axioms step"+s+"\n";
  add(root+"Step"+s,[srcMod,root+"Tree"+b.phase],body);stages.push({phase:s,source:src,target:"pTree"+b.phase,source_rows:a.states.length,target_rows:b.states.length,source_width:a.states[0].length,target_width:b.states[0]?.length??7,partitions:names.length});
 }
 return{files,parts,stages};
}

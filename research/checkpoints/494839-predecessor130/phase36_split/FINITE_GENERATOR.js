function buildPhase36SplitFinite(data) {
  const files=[],partRecords=[],stageRecords=[];
  const ns="W20ScalarT240.Terminal31N12Phase36Split", root="Terminal31N12Phase36Split";
  const options="set_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 12000000\nset_option maxRecDepth 100000\n";
  const header=imports=>imports.map(x=>"import P196.W20ScalarT240."+x).join("\n")+"\n\nnamespace "+ns+"\nopen ExceptionalPrefix PrefixWindow45 PrefixTreeMembership\n"+options+"\n";
  const add=(name,body,imports)=>files.push({path:name+".lean.txt",module:"P196.W20ScalarT240."+name,text:header(imports)+body+"\nend "+ns+"\n",status:"NOT_INVOKED"});
  const list=q=>"["+q.map(v=>Array.isArray(v)?list(v):String(v)).join(",")+"]";
  const tree=qs=>{if(!qs.length)return "(.empty)";const m=Math.floor(qs.length/2);return "(.node "+tree(qs.slice(0,m))+" "+list(qs[m])+" "+tree(qs.slice(m+1))+")";};
  add(root+"Guards","def splitGuard (s : Nat) (q : List Nat) : Bool :=\n  decide (headDigit q ∈ headDomain s) &&\n    (if s = 45 then decide (q.take 4 ∈ Terminal53.terminalDomain 45) else true)\n",["PrefixTreeMembership","HeadDomains","Terminal53Finite"]);
  for(const [tag,stages] of [["early",data.early],["late",data.late_bad_fifth]]) {
    const cap=tag[0].toUpperCase()+tag.slice(1);
    for(const st of stages.slice(1))add(root+cap+"Tree"+st.phase,"def "+tag+"Tree"+st.phase+" : PrefixTree := "+tree(st.states)+"\n\ndef "+tag+"At"+st.phase+" : List (List Nat) := members "+tag+"Tree"+st.phase+"\n",[root+"Guards"]);
  }
  add(root+"Seed","def lateSeeds : List (List Nat) :=\n  earlyAt36.filter (fun q => decide (q.getD 4 0 ≠ 13 ∧ q.getD 4 0 ≠ 15))\n",[root+"EarlyTree36"]);
  for(const [tag,stages] of [["early",data.early],["late",data.late_bad_fifth]]) {
    const cap=tag[0].toUpperCase()+tag.slice(1);
    for(let i=0;i+1<stages.length;i++) {
      const src=stages[i],dst=stages[i+1],s=src.phase;
      if(dst.phase!==s+1)throw Error("Nonconsecutive phase");
      const srcName=i===0?(tag==="early"?"Terminal27N12Phase31Support.at31":"lateSeeds"):tag+"At"+s;
      const srcModule=i===0?(tag==="early"?"Terminal27N12Phase31Support":root+"Seed"):root+cap+"Tree"+s;
      const dstTree=tag+"Tree"+dst.phase,names=[];let body="";
      for(let j=0;j<src.states.length;j+=8) {
        const name="part"+String(j/8).padStart(3,"0"),rows=src.states.slice(j,j+8);names.push(name);
        body+="private def "+name+" : List (List Nat) := "+list(rows)+"\nprivate theorem "+name+"_step :\n    treeStepClaim "+s+" "+name+" "+dstTree+" (splitGuard "+dst.phase+") := by\n  unfold treeStepClaim\n  decide +kernel\n\n";
        partRecords.push({module:root+cap+"Step"+s,name,phase:s,rows:rows.length,source_offset:j,target:dstTree});
      }
      if(!names.length)throw Error("Empty source stage");
      const joined=names.reduceRight((a,n)=>a?n+" ++ ("+a+")":n,"");
      const proof=names.reduceRight((a,n)=>a?"⟨"+n+"_step c, "+a+"⟩":n+"_step c","");
      const theorem=tag+"Step"+s;
      body+="theorem "+theorem+" : treeStepClaim "+s+" "+srcName+" "+dstTree+" (splitGuard "+dst.phase+") := by\n  have partition : "+srcName+" = "+joined+" := by rfl\n  rw [partition]\n  intro c\n  simp only [List.all_append, Bool.and_eq_true]\n  exact "+proof+"\n\n#print axioms "+theorem+"\n";
      add(root+cap+"Step"+s,body,[srcModule,root+cap+"Tree"+dst.phase]);
      stageRecords.push({kind:tag,phase:s,source:srcName,target:dstTree,source_rows:src.states.length,target_rows:dst.states.length,source_width:src.states[0].length,target_width:dst.states[0]?.length??4,partitions:names.length,theorem});
    }
  }
  return {files,partRecords,stageRecords};
}

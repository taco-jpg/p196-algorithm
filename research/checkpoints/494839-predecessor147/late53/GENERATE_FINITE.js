function generateLate53Certificates(data) {
 const rows=data.source_stages;
 const full=data.modes.find(m=>m.mode==="clock_one_three");
 const lit=x=>JSON.stringify(x);
 const header=imports=>imports.map(m=>"import P196.W20ScalarT240."+m).join("\n")+"\n\nnamespace W20ScalarT240.Terminal53LateCarryMasks\nopen ExceptionalPrefix PrefixTreeMembership ActualPrefixForward\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 8000000\nset_option maxRecDepth 100000\n\n";
 const finish="\nend W20ScalarT240.Terminal53LateCarryMasks\n";
 const tree=xs=>{if(!xs.length)return ".empty";const m=Math.floor(xs.length/2);return "(.node "+tree(xs.slice(0,m))+" "+lit(xs[m])+" "+tree(xs.slice(m+1))+")";};
 const compare=(a,b)=>{for(let i=0;i<a.length;i++)if(a[i]!==b[i])return a[i]-b[i];return 0;};
 const files=[],parts=[],checks=[];
 let definitions=header(["Terminal53LateCarryMaskSupport"]);
 for(const st of rows){
   if(st.states.some((r,i)=>i>0&&compare(st.states[i-1],r)>=0))throw Error("saved order "+st.phase);
   definitions+="def tree"+st.phase+" : PrefixTree :=\n  "+tree(st.states)+"\n\n";
   definitions+="def rows"+st.phase+" : List (List Nat) := members tree"+st.phase+"\n\n";
   if(st.phase<65){
     const level=full.levels.find(l=>l.phase===st.phase);
     const table=level.pairs.map(([i,c,d])=>st.states[i].concat([c,d]));
     definitions+="def mask"+st.phase+" : List (List Nat) :=\n  "+lit(table)+"\n\n";
     checks.push({phase:st.phase,row_count:st.states.length,mask_count:table.length});
   }
 }
 files.push({module:"P196.W20ScalarT240.Terminal53LateCarryMaskData",text:definitions+finish});
 for(const st of rows.filter(x=>x.phase<65)){
   const s=st.phase,n=Math.ceil(st.states.length/8),names=[];
   let text=header(["Terminal53LateCarryMaskData"]);
   for(let i=0;i<n;i++){
     const name="rowPart"+s+"_"+i,subset=st.states.slice(8*i,8*i+8);names.push(name);
     text+="private def "+name+" : List (List Nat) := "+lit(subset)+"\n\n";
     text+="private theorem forward"+s+"_part"+i+" :\n    treeStepClaim "+s+" "+name+" tree"+(s+1)+" (lateGuard "+(s+1)+") := by\n  unfold treeStepClaim\n  decide +kernel\n\n";
     if(s===64)text+="private theorem backward64_part"+i+" :\n    finalClaim "+name+" mask64 := by\n  unfold finalClaim\n  decide +kernel\n\n";
     else text+="private theorem backward"+s+"_part"+i+" :\n    backwardClaim "+s+" "+name+" mask"+s+" mask"+(s+1)+" := by\n  unfold backwardClaim\n  decide +kernel\n\n";
     parts.push({phase:s,part:i,rows:subset,first:8*i,count:subset.length});
   }
   const cover=names.join(" ++ ");
   const fold=(kind,i)=>{
     const leaf=kind+s+"_part"+i;
     if(i===n-1)return leaf;
     const rest="("+names.slice(i+1).join(" ++ ")+")";
     if(kind==="forward")return "(append_forward "+s+" "+names[i]+" "+rest+" tree"+(s+1)+" (lateGuard "+(s+1)+") "+leaf+" "+fold(kind,i+1)+")";
     if(s===64)return "(append_final "+names[i]+" "+rest+" mask64 "+leaf+" "+fold(kind,i+1)+")";
     return "(append_backward "+s+" "+names[i]+" "+rest+" mask"+s+" mask"+(s+1)+" "+leaf+" "+fold(kind,i+1)+")";
   };
   text+="theorem forward"+s+" : treeStepClaim "+s+" rows"+s+" tree"+(s+1)+" (lateGuard "+(s+1)+") := by\n  have cover : rows"+s+"="+cover+" := by rfl\n  rw [cover]\n  exact "+fold("forward",0)+"\n\n";
   const bt=s===64?"finalClaim rows64 mask64":"backwardClaim "+s+" rows"+s+" mask"+s+" mask"+(s+1);
   text+="theorem backward"+s+" : "+bt+" := by\n  have cover : rows"+s+"="+cover+" := by rfl\n  rw [cover]\n  exact "+fold("backward",0)+"\n\n";
   text+="#print axioms forward"+s+"\n#print axioms backward"+s+"\n";
   files.push({module:"P196.W20ScalarT240.Terminal53LateCarryMaskStep"+s,text:text+finish});
 }
 let aggregate=header(Array.from({length:12},(_,i)=>"Terminal53LateCarryMaskStep"+(53+i)));
 aggregate+=`/-- A complete saved-family suffix keeps every row and both adjacent inward
carries. The final bit is only bounded, and no edge after64 is required. -/
theorem mask_of_late_trace
    (Q : Nat → List Nat) (C : Nat → Nat)
    (h53 : Q 53∈rows53)
    (hcarry : ∀ s,53≤s → s≤65 → C s≤1)
    (hedge : ∀ s,53≤s → s≤64 → partialEdgeB s (Q s) (Q (s+1)) (C s)=true)
    (hguard : ∀ s,53≤s → s≤65 → lateGuard s (Q s)=true)
    (hone : ∀ s,53≤s → s≤64 →
      ClockOneBoundaryCompatibility.boundaryCompatible s (Q s) (C s) (C (s+1))=true)
    (hthree : ∀ s,53≤s → s≤63 →
      ClockZeroThreeRowBoundaryCompatibility.boundaryCompatible
        s (Q s) (Q (s+1)) (C s) (C (s+1)) (C (s+2))=true) :
    Q 53 ++ [C 53,C 54]∈mask53 := by
  have m53 : Q 53∈rows53 := h53
`;
 for(let s=53;s<=64;s++)aggregate+="  have m"+(s+1)+" : Q "+(s+1)+"∈rows"+(s+1)+" :=\n    forward_of_claim "+s+" (Q "+s+") (Q "+(s+1)+") (C "+s+") rows"+s+" tree"+(s+1)+" (lateGuard "+(s+1)+")\n      (hcarry "+s+" (by decide) (by decide)) m"+s+"\n      (hedge "+s+" (by decide) (by decide))\n      (hguard "+(s+1)+" (by decide) (by decide)) forward"+s+"\n";
 aggregate+="  have a64 : admitted mask64 (Q 64) (C 64) (C 65)=true :=\n    final_of_claim (Q 64) (Q 65) (C 64) (C 65) rows64 mask64\n      (hcarry 64 (by decide) (by decide)) (hcarry 65 (by decide) (by decide)) m64\n      (hedge 64 (by decide) (by decide)) (hguard 64 (by decide) (by decide))\n      (hguard 65 (by decide) (by decide)) (hone 64 (by decide) (by decide)) backward64\n";
 for(let s=63;s>=53;s--)aggregate+="  have a"+s+" : admitted mask"+s+" (Q "+s+") (C "+s+") (C "+(s+1)+")=true :=\n    backward_of_claim "+s+" (Q "+s+") (Q "+(s+1)+") (C "+s+") (C "+(s+1)+") (C "+(s+2)+")\n      rows"+s+" mask"+s+" mask"+(s+1)+"\n      (hcarry "+s+" (by decide) (by decide))\n      (hcarry "+(s+1)+" (by decide) (by decide))\n      (hcarry "+(s+2)+" (by decide) (by decide)) m"+s+"\n      (hedge "+s+" (by decide) (by decide))\n      (hguard "+s+" (by decide) (by decide)) (hguard "+(s+1)+" (by decide) (by decide)) a"+(s+1)+"\n      (hone "+s+" (by decide) (by decide)) (hthree "+s+" (by decide) (by decide)) backward"+s+"\n";
 aggregate+="  exact of_decide_eq_true a53\n\n#print axioms mask_of_late_trace\n"+finish;
 files.push({module:"P196.W20ScalarT240.Terminal53LateCarryMaskTrace",text:aggregate});
 return {files,parts,checks,transition_model_calls:0,Lean_invocations:0};
}

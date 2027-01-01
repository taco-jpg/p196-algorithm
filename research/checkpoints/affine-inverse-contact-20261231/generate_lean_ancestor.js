// Reads the exact witnessed ancestry. Generates original Valid/SafePath source, not a Lean run.
function leanDraft(w){
 const T=w.rows.length-1,cuts=w.loops.map((l,i)=>l.i+i),gs=w.calendar.split("").map(Number);
 const rows=w.rows.map((r,t)=>{
   const q=r.q.slice();
   // The original Valid checker repeats the actual cell at the cut. Pad one
   // loop cell at each cut, so the same original checker can be reused.
   for(let j=w.loops.length-1;j>=0;j--)q.splice(w.loops[j].i,0,w.loops[j].values[t]);
   const full=q.concat(r.center===null?[]:[2*r.center],q.slice().reverse()),C=[0],D=[];
   for(const x of full){const v=x+C.at(-1);D.push(v%10);C.push(Math.floor(v/10));}
   const g=C.at(-1);if(g)D.push(g);
   const ports=Array.from({length:q.length+1},(_,i)=>({l:C[i],h:C[full.length-i],p:g?D[full.length-i]:0}));
   return {q,c:r.center,g,ports,D};
 });
 let checks=0;const req=(b,m)=>{checks++;if(!b)throw Error(m)};
 const enc=a=>a.map(q=>String.fromCharCode(48+q)).join("");
 for(let t=0;t<=T;t++){
   const r=rows[t];req(r.q.slice(0,cuts[0]).some(q=>q>9&&q!==11),"safe prefix");
   for(let j=0;j<cuts.length;j++)req(r.q[cuts[j]]===w.loops[j].values[t],"pad cut value");
   if(t===T)break;
   req(r.g===gs[t],"actual growth");
   const m=r.D.length>>1,actualQ=r.D.slice(0,m).map((q,i)=>q+r.D[r.D.length-1-i]),actualC=r.D.length%2?r.D[m]:null;
   req(String(actualQ)===String(rows[t+1].q)&&actualC===rows[t+1].c,"physical successor");
   for(let j=0;j<cuts.length;j++){
     const i=cuts[j],s=r.ports[i],z=r.ports[i+1],q=r.q[i];
     req(s.l===z.l&&s.h===z.h&&(!r.g||s.p===z.p),"actual repeat state");
     req(Math.floor((q+s.l)/10)===s.l&&Math.floor((q+s.h)/10)===s.h,"repeat carry");
     req(!r.g||(q+s.h)%10===s.p,"repeat pending");
     const out=(q+s.l)%10+(r.g?s.p:(q+s.h)%10);
     req(out===rows[t+1].q[i],"repeat emit");
     const unpadded=w.loops[j].ports[t],ours=r.g?(s.l*2+s.h)*10+s.p:s.l*2+s.h;
     req(ours===unpadded,"independent recovered port");
   }
   const e=r.ports.at(-1);
   req(r.c===null?e.l===e.h:Math.floor((2*r.c+e.l)/10)===e.h,"terminal");
   req(rows[t+1].c===(r.g?(r.c===null?e.p:null):(r.c===null?null:(2*r.c+e.l)%10)),"terminal center");
   req(String(rows[t+1].q.slice(r.q.length))===String(r.g&&r.c!==null?[(2*r.c+e.l)%10+e.p]:[]),"terminal extra");
 }
 const phases=rows.map(r=>`⟨${JSON.stringify(enc(r.q))},${r.c===null?"none":"some "+2*r.c},${JSON.stringify(enc(r.ports.map(s=>20*s.l+10*s.h+(r.g?s.p:0))))},${r.g}⟩`).join(",\n");
 let s=`import MultiwallCutMacro\nimport MultiwallVariableRecharge\n\n/-! SOURCE_ONLY / NOT COMPILED. Eight actual steps from four independent nine stocks.\nOne base loop cell at each cut was inserted to reuse the original Valid interface.\nThe center uses the original doubled coefficient. -/\nnamespace Fusion196.FourNineTimerAncestor\nopen Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily\nopen Fusion196.MultiwallRecharge (Phase)\nopen Fusion196.MultiwallCutMacro\nopen Fusion196.MultiwallVariableRecharge (SafePath SafeWord of_family)\nset_option autoImplicit false\nset_option warningAsError true\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\ndef phases : List Phase := [\n${phases}\n]\ndef phase (t : Nat) : Phase := phases.getD t ⟨\"\",none,\"\",0⟩\ndef cuts : List Nat := [${cuts.join(",")}]\ndef param (u h v z i : Nat) : Nat := if i=${cuts[0]} then u else if i=${cuts[1]} then h else if i=${cuts[2]} then v else if i=${cuts[3]} then z else 0\ndef row (t u h v z : Nat) : Word := word (phase t) (param u h v z) cuts\n\ndef Edge (t : Nat) : Prop := Valid (phase t) (phase (t+1)) cuts\ninstance (t : Nat) : Decidable (Edge t) := by unfold Edge; infer_instance\n`;
 for(let t=0;t<T;t++)s+=`theorem edge_${t} : Edge ${t} := by decide +kernel\n`;
 s+=`theorem finite_edge (t : Nat) (ht : t < ${T}) : Edge t := by\n`;
 for(let t=0;t<T;t++)s+=`  by_cases h${t}:t=${t}\n  · rw [h${t}]; exact edge_${t}\n`;
 s+=`  omega\n\ntheorem step_at (t u h v z : Nat) (ht : t < ${T}) : CompleteStep (row t u h v z) (row (t+1) u h v z) :=\n  step_of_valid _ _ _ _ (finite_edge t ht)\n\ndef SafePre (t : Nat) : Prop := (segment (phase t) 0 ${cuts[0]}).any (fun q=>decide (9<q ∧ q≠11))=true\ninstance (t : Nat) : Decidable (SafePre t) := by unfold SafePre; infer_instance\n`;
 for(let t=0;t<=T;t++)s+=`theorem pre_${t} : SafePre ${t} := by decide +kernel\n`;
 s+=`theorem finite_safe (t : Nat) (ht : t ≤ ${T}) : SafePre t := by\n`;
 for(let t=0;t<=T;t++)s+=`  by_cases h${t}:t=${t}\n  · rw [h${t}]; exact pre_${t}\n`;
 s+=`  omega\n\ntheorem safe_at (t u h v z : Nat) (ht : t ≤ ${T}) : SafeWord (row t u h v z) := by\n  obtain ⟨q,hq,hv⟩:=List.any_eq_true.mp (finite_safe t ht)\n  have he : 9<q ∧ q≠11 := of_decide_eq_true hv\n  refine ⟨q,?_,he⟩\n  change q ∈ segment (phase t) 0 ${cuts[0]} ++ List.replicate (param u h v z ${cuts[0]}) (qAt (phase t) ${cuts[0]}) ++ stretch (phase t) ${cuts[0]} (param u h v z) [${cuts.slice(1).join(",")}]\n  simp only [List.mem_append]\n  exact Or.inl (Or.inl hq)\n\ntheorem ancestor_path (u h v z : Nat) : SafePath ${T} (row 0 u h v z) (row ${T} u h v z) :=\n  of_family (fun t=>row t u h v z) ${T} (fun t ht=>step_at t u h v z ht) (fun t ht=>safe_at t u h v z ht)\n\n#print axioms ancestor_path\nend Fusion196.FourNineTimerAncestor\n`;
 return {s,checks,cuts,rows:rows.map(r=>({q:r.q,c:r.c,g:r.g}))};
}
const fs=require("node:fs");const w=JSON.parse(fs.readFileSync("timer_ancestral_stock_witness.json","utf8"))[0];const d=leanDraft(w);fs.writeFileSync("FourNineTimerAncestor.lean",d.s);console.log({checks:d.checks,cuts:d.cuts});

function render(data){
const list=xs=>"["+xs.join(",")+"]";
const state=s=>"(⟨"+s.map(x=>typeof x==="boolean"?(x?"true":"false"):x).join(",")+"⟩ : State)";
const frame=f=>"(⟨"+list(f.left)+", ["+f.motif+"], "+list(f.right)+", "+(f.center===null?"none":"some "+f.center)+"⟩ : Frame)";
const ns="P196.OriginalMotifScalarSignDebtCountersegments";
let src="import P196.OriginalMotifScalarFlatDebt\nimport P196.OriginalMotifGeometricValue\n\n/-!\nTwo complete original F-F-G-F countersegments for immediate scalar sign/debt charging.\nThe five frame defects stay nonzero in each branch; the productive growth\nstep changes sign, and a complete flat continuation is supplied.\nAll five maximal matched left suffixes have length one. The growth alias\ncharge is one, all three flat suffix losses are zero, and the following\nflat step exactly spends the unit increase in right-stock resource.\nThese are finite original paths, not full Frame returns or actual196 entries.\nThe twenty-field constructor and original all-exponent soundness pattern\nare credited to OriginalMotifScalarAliasChargeOrigin source74a96a.\nNo grid, compiler invocation, or source evaluation was used to select the\nliteral data. SOURCE_ONLY_UNCOMPILED.\n-/\nnamespace "+ns+"\n\nopen Agent107.FoldedTransducer\nopen Agent104.DFASafety.FinitePrefixCertificate\nopen P196.OriginalForwardImage P196.OriginalMotifCertificate\nopen P196.OriginalMotifGeometricValue\nopen P196.OriginalMotifScalarGrowthDebt P196.OriginalMotifScalarFlatDebt\n\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 10000\nset_option maxHeartbeats 4000000\n\n";
for(const [name,b]of Object.entries(data))for(let i=0;i<b.frames.length;i++)src+="private def "+name+"Frame"+i+" : Frame := "+frame(b.frames[i])+"\n";
src+="\n";
for(const [name,b]of Object.entries(data))for(let j=0;j<b.edges.length;j++){
 const e=b.edges[j],a=b.frames[j],z=b.frames[j+1],port=state(e.port),finish=state(e.finish);
 src+="private def "+name+"Edge"+j+" : MotifEdge "+name+"Frame"+j+" "+name+"Frame"+(j+1)+" := by\n";
 let prev="(initial "+e.overflow+")";
 for(let i=0;i<a.left.length;i++){
  const next=state(e.prefixStates[i]);
  src+="  have hp"+i+" : Transition "+prev+" "+a.left[i]+" "+next+" := by decide\n";
  src+="  have ep"+i+" : emit "+prev+" "+a.left[i]+" "+next+".high = "+e.prefixOutput[i]+" := by decide\n";
  prev=next;
 }
 src+="  have hl : Transition "+port+" "+a.motif+" "+port+" := by decide\n";
 src+="  have el : emit "+port+" "+a.motif+" "+port+".high = "+z.motif+" := by decide\n";
 prev=port;
 for(let i=0;i<a.right.length;i++){
  const next=state(e.suffixStates[i]);
  src+="  have hs"+i+" : Transition "+prev+" "+a.right[i]+" "+next+" := by decide\n";
  src+="  have es"+i+" : emit "+prev+" "+a.right[i]+" "+next+".high = "+e.suffixOutput[i]+" := by decide\n";
  prev=next;
 }
 const chain=(prefix,n,last)=>{let t="PairPath.nil "+last;for(let i=n-1;i>=0;i--)t="PairPath.cons "+prefix+i+" ("+t+")";return t;};
 src+="  have hpRaw := "+chain("hp",a.left.length,port)+"\n";
 src+="  have hlRaw := PairPath.cons hl (PairPath.nil "+port+")\n";
 src+="  have hsRaw := "+chain("hs",a.right.length,finish)+"\n";
 src+="  have hprefix : PairPath (initial "+e.overflow+") "+list(a.left)+" "+list(e.prefixOutput)+" "+port+" := by\n    simpa only ["+a.left.map((_,i)=>"ep"+i).join(", ")+"] using hpRaw\n";
 src+="  have hloop : PairPath "+port+" ["+a.motif+"] ["+z.motif+"] "+port+" := by\n    simpa only [el] using hlRaw\n";
 src+="  have hsuffix : PairPath "+port+" "+list(a.right)+" "+list(e.suffixOutput)+" "+finish+" := by\n    simpa only ["+a.right.map((_,i)=>"es"+i).join(", ")+"] using hsRaw\n";
 src+="  exact {\n    overflow := "+e.overflow+"\n    port := "+port+"\n    finish := "+finish+"\n    outLeft := "+list(e.prefixOutput)+"\n    outMotif := ["+z.motif+"]\n    outRight := "+list(e.suffixOutput)+"\n    bridge := []\n    added := "+e.gain+"\n    leftAdded := 0\n    rightAdded := "+e.gain+"\n    added_split := rfl\n    start_valid := by decide\n    prefixPath := hprefix\n    loop := hloop\n    suffix := hsuffix\n    terminal := by decide\n    left_layout := by decide\n    bridge_layout := by decide\n    right_layout := by decide\n    center_layout := by decide\n  }\n\n";
}
src+=String.raw`private theorem ffgf_sound
    {a b c d v : Frame} (e0 : MotifEdge a b) (e1 : MotifEdge b c)
    (e2 : MotifEdge c d) (e3 : MotifEdge d v)
    (h0 : e0.added = 0) (h1 : e1.added = 0)
    (h2 : e2.added = 1) (h3 : e3.added = 0) :
    ∀ k : Nat,
      Ready (a.word k) ∧ Ready (b.word k) ∧ Ready (c.word k) ∧
      Ready (d.word (k+1)) ∧
      stepWord (a.word k) = b.word k ∧
      stepWord (b.word k) = c.word k ∧
      stepWord (c.word k) = d.word (k+1) ∧
      stepWord (d.word (k+1)) = v.word (k+1) ∧
      stepWord (stepWord (stepWord (stepWord (a.word k)))) = v.word (k+1) := by
  intro k
  have s0 := motif_edge_sound e0 k
  have s1 := motif_edge_sound e1 k
  have s2 := motif_edge_sound e2 k
  have s3 := motif_edge_sound e3 (k+1)
  have t0 : stepWord (a.word k) = b.word k := by
    simpa only [h0, Nat.add_zero] using s0.2
  have t1 : stepWord (b.word k) = c.word k := by
    simpa only [h1, Nat.add_zero] using s1.2
  have t2 : stepWord (c.word k) = d.word (k+1) := by
    simpa only [h2] using s2.2
  have t3 : stepWord (d.word (k+1)) = v.word (k+1) := by
    simpa only [h3, Nat.add_zero] using s3.2
  exact ⟨s0.1, s1.1, s2.1, s3.1, t0, t1, t2, t3,
    by rw [t0, t1, t2, t3]⟩

`;
const suffix=(v,q)=>"("+v+".left.reverse.takeWhile (fun x => decide (x = "+q+"))).length";
const front=(v,q)=>"("+v+".right.takeWhile (fun x => decide (x = "+q+"))).length";
const publicTypes=[];
for(const [name,b]of Object.entries(data)){
 const vars=["a","b","c","d","v"],qn=b.frames.map(f=>f.motif),facts=[],proofs=[];
 const add=(fact,proof)=>{facts.push(fact);proofs.push(proof);};
 for(let i=0;i<5;i++)add(vars[i]+" = "+frame(b.frames[i]),"rfl");
 for(let j=0;j<4;j++)add("e"+j+".overflow = "+b.edges[j].overflow,"rfl");
 for(let j=0;j<4;j++)add("e"+j+".added = "+b.edges[j].gain,"rfl");
 for(let j=0;j<4;j++)add("e"+j+".rightAdded = "+b.edges[j].gain,"rfl");
 add("e2.port = "+state(b.edges[2].port),"rfl");add("e2.finish = "+state(b.edges[2].finish),"rfl");
 for(let i=0;i<5;i++)add(suffix(vars[i],qn[i])+" = 1","by decide");
 for(const j of[0,1,3])add(suffix(vars[j],qn[j])+" - "+suffix(vars[j+1],qn[j+1])+" = 0","by decide");
 add("(c.left.reverse.takeWhile (fun x => decide (x % 9 = "+(qn[2]===6?6:3)+"))).length -\n      "+suffix("c",qn[2])+" = 1","by decide");
 add(front("c",qn[2])+" = 1","by decide");add(front("d",qn[3])+" = 1","by decide");add(front("v",qn[4])+" = 0","by decide");
 add(front("c",qn[2])+" < e2.rightAdded + "+front("d",qn[3]),"by decide");
 add("e2.rightAdded + e3.rightAdded + "+front("v",qn[4])+" = "+front("c",qn[2]),"by decide");
 for(let i=0;i<5;i++)add("centralDefect "+vars[i]+" = ("+b.defects[i]+" : Int)","by decide");
 const all=String.raw`∀ k : Nat,
      Ready (a.word k) ∧ Ready (b.word k) ∧ Ready (c.word k) ∧
      Ready (d.word (k+1)) ∧
      stepWord (a.word k) = b.word k ∧
      stepWord (b.word k) = c.word k ∧
      stepWord (c.word k) = d.word (k+1) ∧
      stepWord (d.word (k+1)) = v.word (k+1) ∧
      stepWord (stepWord (stepWord (stepWord (a.word k)))) = v.word (k+1)`;
 const theorem=name+"_birth_sign_switch_without_flat_debt";
 const header="theorem "+theorem+" :\n    ∃ (a b c d v : Frame) (e0 : MotifEdge a b) (e1 : MotifEdge b c)\n      (e2 : MotifEdge c d) (e3 : MotifEdge d v),\n      "+facts.join(" ∧\n      ")+" ∧\n      "+all;
 publicTypes.push({name:theorem,header,facts:facts.length});
 src+="/-- Exact nonzero original scalar segment. No complete Frame return is asserted. -/\n"+header+" := by\n";
 src+="  refine ⟨"+vars.map((_,i)=>name+"Frame"+i).join(", ")+", "+[0,1,2,3].map(i=>name+"Edge"+i).join(", ")+", ?_⟩\n";
 src+="  refine ⟨"+proofs.join(", ")+", ?_⟩\n";
 src+="  exact ffgf_sound "+[0,1,2,3].map(i=>name+"Edge"+i).join(" ")+" rfl rfl rfl rfl\n\n";
}
for(const p of publicTypes)src+="#print axioms "+ns+"."+p.name+"\n";
src+="\nend "+ns+"\n";
return {source:src,publicTypes};
}
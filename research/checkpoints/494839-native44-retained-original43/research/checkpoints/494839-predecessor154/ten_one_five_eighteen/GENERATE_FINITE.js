function generateForestExtension(data) {
 if(data.first_empty_new_phase!==45||data.last_needed_phase!==45||data.parameter.join(",")!=="10,1,5,18")throw Error("scope");
 const ns="W20ScalarT240.Terminal22TenOneFiveEighteenColumn",stem="P196.W20ScalarT240.Terminal22TenOneFiveEighteenColumn";
 const O="Terminal22TenOneEightEighteenNextColumn",M="Terminal22PersistentColumnFiveCut",base="P196.W20ScalarT240.",files=[];
 const row=r=>"["+r.join(",")+"]",rows=a=>"["+a.map(row).join(",")+"]";
 const cmp=(a,b)=>{for(let i=0;i<a.length;i++)if(a[i]!==b[i])return a[i]-b[i];return a.length-b.length;};
 const tree=a=>{if(!a.length)return ".empty";const m=Math.floor(a.length/2);return "(.node "+tree(a.slice(0,m))+" "+row(a[m])+" "+tree(a.slice(m+1))+")";};
 const head=imports=>imports.map(x=>"import "+x).join("\n")+"\n\nnamespace "+ns+"\nopen ExceptionalPrefix PrefixWindow45 PrefixTreeMembership PrefixTreeForest\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 16000000\nset_option maxRecDepth 100000\n\n";
 const end="\nend "+ns+"\n";
 const add=(suffix,text,kind)=>files.push({module:stem+suffix,path:"source/P196/W20ScalarT240/Terminal22TenOneFiveEighteenColumn"+suffix+".lean.txt",text,kind});
 const ordered=new Map();
 let trees=head([base+"PrefixTreeForest",base+O+"Guards",...data.levels.flatMap(l=>[base+O+"Tree"+l.phase,base+M+"Tree"+l.phase])]);
 for(const l of data.levels){
  const a=l.nodes.map(n=>n.row).sort(cmp);
  if(new Set(a.map(x=>x.join(","))).size!==a.length||a.some(r=>r.some(x=>!Number.isInteger(x)||x<0||x>18)))throw Error("rows");
  ordered.set(l.phase,a);
  trees+="def rTree"+l.phase+" : PrefixTree := "+tree(a)+"\n\ndef rAt"+l.phase+" : List (List Nat) := members rTree"+l.phase+"\n\n";
  trees+="def fTree"+l.phase+" : Forest := .join (.join (.leaf "+O+".pTree"+l.phase+") (.leaf "+M+".nTree"+l.phase+")) (.leaf rTree"+l.phase+")\n\ndef fAt"+l.phase+" : List (List Nat) := forestMembers fTree"+l.phase+"\n\n";
 }
 add("Trees",trees+end,"persistent_forest_data");
 let parts=0;const phases=[];
 for(let s=22;s<45;s++){
  const a=ordered.get(s),chunks=[];for(let i=0;i<a.length;i+=32)chunks.push(a.slice(i,i+32));if(!chunks.length)throw Error("empty source");
  const names=chunks.map((_,i)=>"rows"+s+"_"+String(i).padStart(3,"0")),proofs=chunks.map((_,i)=>"part"+s+"_"+String(i).padStart(3,"0"));
  let text=head([stem+"Trees"]);
  for(let i=0;i<chunks.length;i++){
   text+="def "+names[i]+" : List (List Nat) := "+rows(chunks[i])+"\n\ntheorem "+proofs[i]+" : forestStepClaim "+s+" "+names[i]+" fTree"+(s+1)+" ("+O+".extendedGuard "+(s+1)+") := by\n  unfold forestStepClaim\n  decide +kernel\n\n#print axioms "+proofs[i]+"\n\n";parts++;
  }
  add("Parts"+s,text+end,"new_transition_checks");
  phases.push({s,names,proofs});
 }
 let finite=head([base+O+"Finite",base+M+"Finite",stem+"Seeds",...phases.map(p=>stem+"Parts"+p.s)]);
 for(const {s,names,proofs} of phases){
  const n=s+1,guard="("+O+".extendedGuard "+n+")",old=".leaf "+O+".pTree"+n,mid=".leaf "+M+".nTree"+n,extra=".leaf rTree"+n;
  finite+="theorem partition"+s+" : rAt"+s+"="+names.join(" ++ ")+" := by\n  decide +kernel\n\n";
  finite+="theorem newStep"+s+" : forestStepClaim "+s+" rAt"+s+" fTree"+n+" "+guard+" := by\n  intro c\n  rewrite [partition"+s+"]\n";
  finite+=names.length===1?"  exact "+proofs[0]+" c\n":"  simp only [List.all_append, Bool.and_eq_true]\n  exact ⟨"+proofs.map(p=>p+" c").join(",")+"⟩\n";
  finite+="\ntheorem step"+s+" : forestStepClaim "+s+" fAt"+s+" fTree"+n+" "+guard+" := by\n";
  finite+="  have hOld : forestStepClaim "+s+" "+O+".pAt"+s+" fTree"+n+" "+guard+" :=\n    extend_right "+s+" "+O+".pAt"+s+" (.join ("+old+") ("+mid+")) ("+extra+") "+guard+"\n      (extend_right "+s+" "+O+".pAt"+s+" ("+old+") ("+mid+") "+guard+"\n        (from_tree_step "+s+" "+O+".pAt"+s+" "+O+".pTree"+n+" "+guard+" "+O+".step"+s+"))\n";
  finite+="  have hMid : forestStepClaim "+s+" "+M+".nAt"+s+" fTree"+n+" "+guard+" :=\n    extend_right "+s+" "+M+".nAt"+s+" (.join ("+old+") ("+mid+")) ("+extra+") "+guard+"\n      (from_pair_step "+s+" "+M+".nAt"+s+" "+O+".pTree"+n+" "+M+".nTree"+n+" "+guard+" "+M+".newStep"+s+")\n";
  finite+="  exact append_sources "+s+" ("+O+".pAt"+s+" ++ "+M+".nAt"+s+") rAt"+s+" fTree"+n+" "+guard+"\n    (append_sources "+s+" "+O+".pAt"+s+" "+M+".nAt"+s+" fTree"+n+" "+guard+" hOld hMid) newStep"+s+"\n\n";
  finite+="#print axioms partition"+s+"\n#print axioms newStep"+s+"\n#print axioms step"+s+"\n\n";
 }
 finite+="theorem empty45 : fAt45=[] := by\n  change ("+O+".pAt45 ++ "+M+".nAt45) ++ rAt45 = []\n  simp only ["+O+".empty45, "+M+".empty45, List.nil_append, rAt45, rTree45, members]\n\n#print axioms empty45\n";
 add("Finite",finite+end,"reuse_prior_layers_and_assemble");
 const seed=head([stem+"Trees"])+"def seed : List Nat := "+row(data.seed)+"\n\ntheorem seed_extension_mem : ∀ q : Fin 18, seed ++ [q.val] ∈ rAt22 := by\n  decide +kernel\n\ntheorem seed_extension_forest_mem (q : Fin 18) : seed ++ [q.val] ∈ fAt22 := by\n  exact List.mem_append.mpr (Or.inr (seed_extension_mem q))\n\n#print axioms seed_extension_mem\n#print axioms seed_extension_forest_mem\n"+end;
 add("Seeds",seed,"exact_eighteen_seed_cover");
 return {files,metrics:{modules:files.length,trees:data.levels.length,parts,transition_steps:23,axiom_prints:parts+72,new_states:data.counts.new_states,old_states_reproved:0,old_transition_checks_replayed:0},qualification:"SOURCE_ONLY_NOT_INVOKED. All new finite transitions use actual partialEdgeB and inherited extendedGuard; old tree and pair-tree certificates are imported and lifted into a persistent forest without proving their rows again."};
}

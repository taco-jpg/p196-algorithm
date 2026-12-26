function generateFivePersistentColumnFinite(data) {
 if(data.first_empty_new_phase!==45||data.last_needed_phase!==45)throw Error("Expected shared phase45 closure");
 const ns="W20ScalarT240.Terminal22PersistentColumnFiveCut",stem="P196.W20ScalarT240.Terminal22PersistentColumnFiveCut";
 const oldNs="Terminal22TenOneEightEighteenNextColumn",oldStem="P196.W20ScalarT240."+oldNs,files=[];
 const row=r=>"["+r.join(",")+"]",rows=a=>"["+a.map(row).join(",")+"]";
 const cmp=(a,b)=>{for(let i=0;i<a.length;i++)if(a[i]!==b[i])return a[i]-b[i];return a.length-b.length;};
 const tree=a=>{if(!a.length)return ".empty";const m=Math.floor(a.length/2);return "(.node "+tree(a.slice(0,m))+" "+row(a[m])+" "+tree(a.slice(m+1))+")";};
 const head=imports=>imports.map(x=>"import "+x).join("\n")+"\n\nnamespace "+ns+"\nopen ExceptionalPrefix PrefixWindow45 PrefixTreeMembership PrefixTreeUnion\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 16000000\nset_option maxRecDepth 100000\n\n";
 const end="\nend "+ns+"\n";
 const add=(suffix,text,kind)=>files.push({module:stem+suffix,path:"source/P196/W20ScalarT240/Terminal22PersistentColumnFiveCut"+suffix+".lean.txt",text,kind});
 const ordered=new Map();
 for(const l of data.levels){
  const a=l.nodes.map(n=>n.row).sort(cmp);
  if(new Set(a.map(x=>x.join(","))).size!==a.length)throw Error("duplicate row");
  ordered.set(l.phase,a);
  add("Tree"+l.phase,head(["P196.W20ScalarT240.PrefixTreeUnion"])+"def nTree"+l.phase+" : PrefixTree := "+tree(a)+"\n\ndef nAt"+l.phase+" : List (List Nat) := members nTree"+l.phase+"\n"+end,"new_dead_tree");
 }
 let parts=0,groups=0;
 for(let s=22;s<45;s++){
  const a=ordered.get(s),chunks=[];for(let i=0;i<a.length;i+=32)chunks.push(a.slice(i,i+32));
  if(!chunks.length)throw Error("unexpected empty source");
  const names=chunks.map((_,i)=>"rows"+s+"_"+String(i).padStart(3,"0")),proofs=chunks.map((_,i)=>"part"+s+"_"+String(i).padStart(3,"0")),imports=[];
  for(let b=0;b<chunks.length;b+=8){
   const suffix="Parts"+s+"_"+String(b/8).padStart(2,"0");imports.push(stem+suffix);groups++;
   let text=head([stem+"Tree"+(s+1),oldStem+"Tree"+(s+1),oldStem+"Guards"]);
   for(let i=b;i<Math.min(b+8,chunks.length);i++){
    text+="def "+names[i]+" : List (List Nat) := "+rows(chunks[i])+"\n\n";
    text+="theorem "+proofs[i]+" : pairTreeStepClaim "+s+" "+names[i]+" "+oldNs+".pTree"+(s+1)+" nTree"+(s+1)+" ("+oldNs+".extendedGuard "+(s+1)+") := by\n  unfold pairTreeStepClaim\n  decide +kernel\n\n#print axioms "+proofs[i]+"\n\n";parts++;
   }
   add(suffix,text+end,"new_finite_partition_checks");
  }
  let text=head([stem+"Tree"+s,...imports]);
  text+="theorem partition"+s+" : nAt"+s+"="+names.join(" ++ ")+" := by\n  decide +kernel\n\n";
  text+="theorem newStep"+s+" : pairTreeStepClaim "+s+" nAt"+s+" "+oldNs+".pTree"+(s+1)+" nTree"+(s+1)+" ("+oldNs+".extendedGuard "+(s+1)+") := by\n  intro c\n  rewrite [partition"+s+"]\n";
  text+=names.length===1?"  exact "+proofs[0]+" c\n":"  simp only [List.all_append, Bool.and_eq_true]\n  exact ⟨"+proofs.map(n=>n+" c").join(",")+"⟩\n";
  text+="\n#print axioms partition"+s+"\n#print axioms newStep"+s+"\n";
  add("Step"+s,text+end,"new_finite_step_assembly");
 }
 add("Seeds",head([stem+"Tree22"])+
   "def seedRows : List (List Nat) := "+rows(data.seeds.map(s=>s.row))+"\n\n"+
   "def seed (i : Fin 5) : List Nat := seedRows.getD i.val []\n\n"+
   "theorem seed_extension_mem : ∀ i : Fin 5, ∀ x : Fin 19, seed i ++ [x.val] ∈ nAt22 := by\n  decide +kernel\n\n#print axioms seed_extension_mem\n"+end,"new_five_seed_cover");
 add("Finite",head([oldStem+"Finite",stem+"Seeds",...Array.from({length:23},(_,i)=>stem+"Step"+(i+22))])+
   "theorem empty45 : nAt45=[] := by\n  rfl\n\n#print axioms empty45\n"+end,"new_finite_aggregate_reuses_old");
 return{files,metrics:{modules:files.length,trees:data.levels.length,parts,part_groups:groups,steps:23,axiom_prints:parts+48,new_states:data.counts.new_states,links_to_prior:data.counts.links_to_prior,prior_states_reproved:0},qualification:"All sources NOT_INVOKED. New finite checks validate actual partialEdgeB plus the exact inherited extendedGuard. Each new successor may enter the old closed tree or the new closed tree. The existing old finite100 is imported, never regenerated or re-proved."};
}

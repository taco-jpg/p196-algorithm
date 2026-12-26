function generateNextColumnFinite(data) {
 if(data.first_empty_phase!==45)throw Error("Expected phase45 closure");
 const ns="W20ScalarT240.Terminal22TenOneEightEighteenNextColumn",stem="P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumn",files=[];
 const row=r=>"["+r.join(",")+"]",rows=a=>"["+a.map(row).join(",")+"]";
 const cmp=(a,b)=>{for(let i=0;i<a.length;i++)if(a[i]!==b[i])return a[i]-b[i];return a.length-b.length;};
 const tree=a=>{if(!a.length)return ".empty";const m=Math.floor(a.length/2);return "(.node "+tree(a.slice(0,m))+" "+row(a[m])+" "+tree(a.slice(m+1))+")";};
 const head=imports=>imports.map(x=>"import "+x).join("\n")+"\n\nnamespace "+ns+"\nopen ExceptionalPrefix PrefixWindow45 PrefixTreeMembership\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 12000000\nset_option maxRecDepth 100000\n\n";
 const end="\nend "+ns+"\n";
 function add(suffix,text,kind){files.push({module:stem+suffix,path:"source/P196/W20ScalarT240/Terminal22TenOneEightEighteenNextColumn"+suffix+".lean.txt",text,kind});}
 const ordered=new Map();
 for(const l of data.levels){
  const a=l.nodes.map(n=>n.row).sort(cmp);if(new Set(a.map(x=>x.join(","))).size!==a.length)throw Error("Duplicate full row");
  ordered.set(l.phase,a);
  add("Tree"+l.phase,head(["P196.W20ScalarT240.PrefixTreeMembership"])+
   "def pTree"+l.phase+" : PrefixTree := "+tree(a)+"\n\ndef pAt"+l.phase+" : List (List Nat) := members pTree"+l.phase+"\n"+end,"finite_tree");
 }
 let partsTotal=0,groupsTotal=0;
 for(let s=22;s<45;s++){
  const a=ordered.get(s),chunks=[];for(let i=0;i<a.length;i+=32)chunks.push(a.slice(i,i+32));
  const names=chunks.map((_,i)=>"rows"+s+"_"+String(i).padStart(3,"0"));
  const partNames=chunks.map((_,i)=>"part"+s+"_"+String(i).padStart(3,"0"));
  const groups=[];
  for(let b=0;b<chunks.length;b+=8){
   const suffix="Parts"+s+"_"+String(b/8).padStart(2,"0");groups.push(stem+suffix);groupsTotal++;
   let text=head([stem+"Guards",stem+"Tree"+s,stem+"Tree"+(s+1)]);
   for(let i=b;i<Math.min(b+8,chunks.length);i++){
    text+="def "+names[i]+" : List (List Nat) := "+rows(chunks[i])+"\n\n";
    text+="theorem "+partNames[i]+" : treeStepClaim "+s+" "+names[i]+" pTree"+(s+1)+" (extendedGuard "+(s+1)+") := by\n  unfold treeStepClaim\n  decide +kernel\n\n#print axioms "+partNames[i]+"\n\n";partsTotal++;
   }
   add(suffix,text+end,"finite_partition_checks");
  }
  let text=head(groups);
  text+="theorem partition"+s+" : pAt"+s+"="+names.join(" ++ ")+" := by\n  decide +kernel\n\n";
  text+="theorem step"+s+" : treeStepClaim "+s+" pAt"+s+" pTree"+(s+1)+" (extendedGuard "+(s+1)+") := by\n  intro c\n  rewrite [partition"+s+"]\n";
  if(names.length===1)text+="  exact "+partNames[0]+" c\n";
  else text+="  simp only [List.all_append, Bool.and_eq_true]\n  exact ⟨"+partNames.map(n=>n+" c").join(",")+"⟩\n";
  text+="\n#print axioms partition"+s+"\n#print axioms step"+s+"\n";
  add("Step"+s,text+end,"finite_step_assembly");
 }
 add("Seeds",head([stem+"Guards",stem+"Tree22"])+
  "theorem seed_extension_mem : ∀ x : Fin 19, seed ++ [x.val] ∈ pAt22 := by\n  decide +kernel\n\n#print axioms seed_extension_mem\n"+end,"finite_seed_cover");
 add("Finite",head([stem+"Seeds",...Array.from({length:23},(_,i)=>stem+"Step"+(i+22))])+
  "theorem empty45 : pAt45=[] := by\n  rfl\n\n#print axioms empty45\n"+end,"finite_aggregate");
 return{files,metrics:{modules:files.length,trees:data.levels.length,parts:partsTotal,part_groups:groupsTotal,steps:23,axiom_prints:partsTotal+46+2,states:data.counts.states,edges:data.counts.edges},qualification:"Source generated from the saved selected-column lift; every finite treeStepClaim checks the original partialEdgeB and exact extended guard. All modules NOT_INVOKED."};
}

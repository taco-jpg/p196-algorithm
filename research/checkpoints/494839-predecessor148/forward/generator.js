function generateFiveRowForward(selection) {
 const ns="Terminal22FiveRowJointCut",full="W20ScalarT240."+ns;
 const lit=q=>"["+q.join(",")+"]",many=qs=>"["+qs.map(lit).join(", ")+"]";
 const files=[],metadata=[];
 const add=(suffix,imports,body)=>{const module="P196.W20ScalarT240."+ns+suffix;files.push({module,path:"source/"+module.replaceAll(".","/")+".lean.txt",text:imports.map(x=>"import "+x).join("\n")+"\n\nnamespace "+full+"\nopen ExceptionalPrefix PrefixWindow45 PrefixTreeMembership\nopen FiveRowCarryTaggedPrefixTransport ClockZeroFiveRowCellFinite\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 12000000\nset_option maxRecDepth 100000\n\n"+body+"\n\nend "+full+"\n"});};
 const own=s=>"P196.W20ScalarT240."+ns+s;
 const tree=xs=>{if(!xs.length)return ".empty";const m=Math.floor(xs.length/2);return "(.node "+tree(xs.slice(0,m))+" "+lit(xs[m])+" "+tree(xs.slice(m+1))+")";};
 const concat=xs=>xs.reduceRight((a,n)=>a?n+" ++ ("+a+")":n,"");
 const conj=xs=>xs.reduceRight((a,n)=>a?"And.intro ("+n+") ("+a+")":n,"");
 add("Guards",["P196.W20ScalarT240.FiveRowCarryTaggedPrefixTransport","P196.W20ScalarT240.ClockZeroFiveRowDeltaCellFinite","P196.W20ScalarT240.Terminal22TenOneTwoSevenCutGuards"],
 "def targetGuard (s : Nat) (q : List Nat) : Bool :=\n  Terminal22TenOneTwoSevenCut.targetGuard s q\n\ntheorem members_selectTrees (a b c : Nat) (trees : List PrefixTree) :\n    members (selectTree a b c trees)=selectRows a b c (trees.map members) := by\n  unfold selectTree selectRows\n  generalize tagIndex a b c = n\n  induction trees generalizing n with\n  | nil => simp [List.getD, members]\n  | cons t ts ih =>\n      cases n with\n      | zero => rfl\n      | succ n => exact ih n\n\n#print axioms members_selectTrees");
 for(const level of selection.levels){
  const s=level.phase,ts=level.families.map(tree);
  add("Tree"+s,[own("Guards")],"def pTrees"+s+" : List PrefixTree :=\n  ["+ts.join(",\n   ")+"]\n\ndef pAt"+s+" : List (List (List Nat)) := pTrees"+s+".map members\n\ntheorem members_select"+s+" (a b c : Nat) :\n    members (selectTree a b c pTrees"+s+")=selectRows a b c pAt"+s+" :=\n  members_selectTrees a b c pTrees"+s+"\n\n#print axioms members_select"+s);
 }

 for(const level of selection.levels.filter(x=>x.phase<51)){
  const s=level.phase,n=s+2,parts=[],groups=[];
  const guards=[s+1,s+2,s+3,s+4].map(x=>"(targetGuard "+x+")").join(" ");
  const claim=name=>"fiveRowStepClaim "+s+" "+name+" pTrees"+n+" extendedCellB "+guards;
  for(let tag=0;tag<8;tag++)for(let j=0;j<level.families[tag].length;j+=16){
   const name="part"+s+"_"+tag+"_"+String(j/16).padStart(3,"0");
   const slots=Array.from({length:8},(_,i)=>i===tag?many(level.families[tag].slice(j,j+16)):"[]");
   parts.push({name,tag,rows:Math.min(16,level.families[tag].length-j),body:"def "+name+" : List (List (List Nat)) :=\n  ["+slots.join(",\n   ")+"]\n\ntheorem "+name+"_step :\n    "+claim(name)+" := by\n  unfold fiveRowStepClaim\n  decide +kernel"});
  }
  for(let j=0;j<parts.length;j+=8){
   const suffix="Parts"+s+"_"+String(j/8).padStart(2,"0");groups.push(suffix);
   add(suffix,[own("Tree"+n)],parts.slice(j,j+8).map(p=>p.body+"\n\n#print axioms "+p.name+"_step").join("\n\n"));
  }
  const expr=concat(parts.map(p=>"selectRows c.val d.val e.val "+p.name));
  const partProofs=parts.map(p=>p.name+"_step c d e f g");
  let body="theorem partition"+s+" :\n  ∀ c d e : Fin 2,\n    selectRows c.val d.val e.val pAt"+s+"=\n      "+expr+" := by\n  decide +kernel\n\ntheorem step"+s+" :\n    "+claim("pAt"+s)+" := by\n  intro c d e f g\n  rw [partition"+s+" c d e]\n  simp only [List.all_append, Bool.and_eq_true]\n  exact "+conj(partProofs)+"\n\n#print axioms partition"+s+"\n#print axioms step"+s;
  add("Step"+s,[own("Tree"+s),own("Tree"+n),...groups.map(own)],body);
  metadata.push({phase:s,source_rows:level.counts,parts:parts.length,part_modules:groups.length});
 }
 let seedBody="";
 for(let i=0;i<selection.roots.length;i++){
  const root=selection.roots[i],name="seed"+i,extra=root.carry23_or24_required?"    (cR.val=1 ∨ cS.val=1) →\n":"";
  seedBody+="def "+name+" : List Nat := "+lit(root.row22)+"\n\ntheorem "+name+"_step :\n  ∀ cQ cR cS cT : Fin 2,\n    let r := (partialRaw 22 "+name+" cQ.val).drop (advance 22)\n    partialEdgeB 22 "+name+" r cQ.val=true →\n"+extra+"    PrefixTreeMembership.contains r (selectTree cR.val cS.val cT.val pTrees23)=true := by\n  decide +kernel\n\n#print axioms "+name+"_step\n\n";
 }
 add("Seeds",[own("Tree23")],seedBody.trim());
 add("Finite",selection.levels.filter(x=>x.phase<51).map(x=>own("Step"+x.phase)).concat([own("Seeds")]),"theorem empty51 : ∀ c d e : Fin 2,\n    selectRows c.val d.val e.val pAt51=[] := by\n  decide +kernel\n\n#print axioms empty51");
 if(files.some(f=>/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(f.text.replace(/#print axioms/g,""))))throw Error("forbidden proof shortcut");
 return {schema:"P196.five-row-complete-forward-source.v1",status:"SOURCE_ONLY_NOT_INVOKED",namespace:full,files,metadata,counts:{sources:files.length,states:selection.counts.nodes,parts:metadata.reduce((a,x)=>a+x.parts,0),part_modules:metadata.reduce((a,x)=>a+x.part_modules,0),axiom_prints:files.reduce((a,f)=>a+(f.text.match(/#print axioms/g)||[]).length,0)},scope:selection.scope,model_queries:0};
}

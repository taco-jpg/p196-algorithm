function generateOneThreeRowCut(selection){
 const ns="Terminal22TenOneTwoSevenCut",full="W20ScalarT240."+ns,expect=(v,m)=>{if(!v)throw Error(m);},lit=q=>"["+q.join(",")+"]",lists=qs=>"["+qs.map(lit).join(",\n  ")+"]";
 const cmp=(a,b)=>{for(let i=0;i<a.length;i++)if(a[i]!==b[i])return a[i]-b[i];return a.length-b.length;};
 const levels=[...selection.common,...selection.branches.B.slice(1)],phases=levels.map(x=>x.phase),rows={};
 expect(JSON.stringify(phases)===JSON.stringify([22,...Array.from({length:16},(_,i)=>23+2*i)]),"phase schedule");
 for(const l of levels){rows[l.phase]=[0,1].map(c=>l.nodes.filter(n=>n.carry===c).map(n=>n.row).sort(cmp));for(let c=0;c<2;c++)expect(new Set(rows[l.phase][c].map(q=>q.join(","))).size===rows[l.phase][c].length,"unique rows");}
 for(let c=0;c<2;c++){const b=selection.branches.B[0].nodes.filter(n=>n.carry===c).map(n=>n.row).sort(cmp);expect(JSON.stringify(rows[45][c])===JSON.stringify(b),"same45 B rows");}
 expect(selection.branches.A[0].nodes.length===0&&rows[53].every(x=>x.length===0),"noA and empty53");
 const seedRows=[selection.root.row];for(let c=0;c<2;c++)expect(JSON.stringify(rows[22][c])===JSON.stringify(seedRows),"initial");
 const files=[],partsMeta=[];
 function add(suffix,imports,body){const module="P196.W20ScalarT240."+ns+suffix;files.push({module,path:"source/"+module.replaceAll(".","/")+".lean.txt",text:imports.map(x=>"import "+x).join("\n")+"\n\nnamespace "+full+"\nopen ExceptionalPrefix PrefixWindow45 PrefixTreeMembership CarryTaggedPrefixTransport TwoStepCarryTaggedPrefixTransport\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 12000000\nset_option maxRecDepth 100000\n\n"+body+"\n\nend "+full+"\n"});}
 add("Guards",["P196.W20ScalarT240.TwoStepCarryTaggedPrefixTransport","P196.W20ScalarT240.Terminal22N12OneCoefficientRestrictionGuards","P196.W20ScalarT240.Terminal53CarryDomain"],
 "def targetGuard (s : Nat) (q : List Nat) : Bool :=\n  ((Terminal22N12OneCoefficientRestriction.restrictionGuard s q &&\n    (if 45≤s ∧ s≤53 then decide (q.take (profileWidth s)∈Terminal53.terminalDomain s) else true)) &&\n    (if s=53 then decide ((q.getD 1 0,q.getD 2 0)∈Terminal53CarryDomain.pairDomain) else true))\n\n"+
 "theorem members_selectTree (c : Nat) (zero one : PrefixTree) :\n    members (selectTree c zero one)=selectRows c (members zero) (members one) := by\n  by_cases h : c=0\n  · simp only [selectTree,selectRows,if_pos h]\n  · simp only [selectTree,selectRows,if_neg h]\n\n#print axioms members_selectTree");
 add("Seeds",["P196.W20ScalarT240."+ns+"Guards"],
 "def badParameters : List (Nat × Nat × Nat × Nat) := [(10,1,2,7)]\n\ndef seed (V K x y : Nat) : List Nat :=\n  [18,11,6,13,16,15,9,7,5+(V+K)/10,(V+1)%10+(V+K)%10,x,y]\n\ndef badSeeds : List (List Nat) :=\n  "+lists(seedRows)+"\n\ndef pAt22_0 : List (List Nat) := badSeeds\ndef pAt22_1 : List (List Nat) := badSeeds\n\ntheorem seed_mem (V K x y : Nat) (h : (V,K,x,y)∈badParameters) :\n    seed V K x y∈badSeeds := by\n  have mapped : badSeeds=badParameters.map (fun p => seed p.1 p.2.1 p.2.2.1 p.2.2.2) := by rfl\n  rw [mapped]\n  exact List.mem_map.mpr ⟨(V,K,x,y),h,rfl⟩\n\n#print axioms seed_mem");
 function tree(qs){if(!qs.length)return ".empty";const m=Math.floor(qs.length/2);return "(.node "+tree(qs.slice(0,m))+" "+lit(qs[m])+" "+tree(qs.slice(m+1))+")";}
 for(const s of phases.slice(1)){let body="";for(let c=0;c<2;c++)body+="def pTree"+s+"_"+c+" : PrefixTree :=\n  "+tree(rows[s][c])+"\n\ndef pAt"+s+"_"+c+" : List (List Nat) := members pTree"+s+"_"+c+"\n\n";add("Tree"+s,["P196.W20ScalarT240."+ns+"Guards"],body.trim());}
 const app=names=>names.reduceRight((a,n)=>a?n+" ++ ("+a+")":n,""),ands=names=>names.reduceRight((a,n)=>a?"And.intro ("+n+") ("+a+")":n,"");
 let totalParts=0;
 for(let i=0;i<phases.length-1;i++){
  const s=phases[i],n=phases[i+1],single=s===22,claim=single?"taggedStepClaim":"twoStepClaim",args=single?"c d":"c d e",guards=single?"(targetGuard "+n+")":"(targetGuard "+(s+1)+") (targetGuard "+n+")";
  let body="",parts=[[],[]];
  for(let c=0;c<2;c++)for(let j=0;j<rows[s][c].length;j+=16){
   const name="part"+s+"_"+c+"_"+String(j/16).padStart(3,"0");parts[c].push(name);totalParts++;
   body+="private def "+name+" : List (List Nat) :=\n  "+lists(rows[s][c].slice(j,j+16))+"\n\nprivate theorem "+name+"_step :\n    "+claim+" "+s+" "+(c===0?name:"[]")+" "+(c===1?name:"[]")+" pTree"+n+"_0 pTree"+n+"_1 "+guards+" := by\n  unfold "+claim+"\n  decide +kernel\n\n";
  }
  body+="theorem step"+s+" :\n    "+claim+" "+s+" pAt"+s+"_0 pAt"+s+"_1 pTree"+n+"_0 pTree"+n+"_1 "+guards+" := by\n  intro "+args+"\n  by_cases hc : c.val=0\n";
  for(let c=0;c<2;c++){const names=parts[c],pos=c===0?"if_pos":"if_neg";if(!names.length){body+="  · simp only [selectRows,"+pos+" hc,pAt"+s+"_"+c+",members,List.all_nil]\n";continue;}
   body+="  · have partition : pAt"+s+"_"+c+"="+app(names)+" := by rfl\n    simp only [selectRows,"+pos+" hc,partition,List.all_append,Bool.and_eq_true]\n    exact "+ands(names.map(name=>"by simpa only [selectRows,"+pos+" hc] using ("+name+"_step "+args+")"))+"\n";
  }
  body+="\n#print axioms step"+s;add("Step"+s,["P196.W20ScalarT240."+ns+(single?"Seeds":"Tree"+s),"P196.W20ScalarT240."+ns+"Tree"+n],body);
  partsMeta.push({phase:s,target:n,kind:single?"single":"two-step",parts:parts.map(x=>x.length),source_rows:rows[s].map(x=>x.length),target_rows:rows[n].map(x=>x.length)});
 }
 expect(files.length===34,"34 sources");expect(files.every(f=>!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(f.text.replace(/#print axioms/g,""))),"proof shortcut");
 return{schema:"P196.one-three-row-cut-generated.v1",status:"GENERATED_NOT_INVOKED",namespace:full,files,counts:{sources:34,trees:16,steps:16,two_steps:15,closed_partitions:totalParts,axiom_prints:18,carry_nodes:levels.reduce((a,s)=>a+s.nodes.length,0)},partitions:partsMeta,rows_by_phase_and_carry:rows};
}
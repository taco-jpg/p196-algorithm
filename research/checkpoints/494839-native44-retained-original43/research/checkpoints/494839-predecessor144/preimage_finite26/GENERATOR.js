function generatePreimageThreeRowCut(selection){
 const ns="Terminal21TenOneSixNineCut",full="W20ScalarT240."+ns,expect=(v,m)=>{if(!v)throw Error(m);},lit=q=>"["+q.join(",")+"]",lists=qs=>"["+qs.map(lit).join(",\n  ")+"]";
 const cmp=(a,b)=>{for(let i=0;i<a.length;i++)if(a[i]!==b[i])return a[i]-b[i];return a.length-b.length;};
 const levels=selection.common,phases=levels.map(x=>x.phase),rows={};
 expect(JSON.stringify(phases)===JSON.stringify(Array.from({length:13},(_,i)=>21+2*i)),"phase schedule");
 for(const l of levels){rows[l.phase]=[0,1].map(c=>l.nodes.filter(n=>n.carry===c).map(n=>n.row).sort(cmp));for(let c=0;c<2;c++)expect(new Set(rows[l.phase][c].map(q=>q.join(","))).size===rows[l.phase][c].length,"unique rows");}
 expect(rows[45].every(x=>x.length===0),"empty45");
 const seedRows=[selection.source21];expect(JSON.stringify(rows[21][0])===JSON.stringify(seedRows)&&rows[21][1].length===0,"initial unique carry0");
 const files=[],partsMeta=[];
 function add(suffix,imports,body){const module="P196.W20ScalarT240."+ns+suffix;files.push({module,path:"source/"+module.replaceAll(".","/")+".lean.txt",text:imports.map(x=>"import "+x).join("\n")+"\n\nnamespace "+full+"\nopen ExceptionalPrefix PrefixWindow45 PrefixTreeMembership CarryTaggedPrefixTransport TwoStepCarryTaggedPrefixTransport\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 12000000\nset_option maxRecDepth 100000\n\n"+body+"\n\nend "+full+"\n"});}
 add("Guards",["P196.W20ScalarT240.TwoStepCarryTaggedPrefixTransport","P196.W20ScalarT240.Terminal22N12OneCoefficientRestrictionGuards"],"def targetGuard (s : Nat) (q : List Nat) : Bool :=\n  Terminal22N12OneCoefficientRestriction.restrictionGuard s q\n\ntheorem members_selectTree (c : Nat) (zero one : PrefixTree) :\n    members (selectTree c zero one)=selectRows c (members zero) (members one) := by\n  by_cases h : c=0\n  · simp only [selectTree,selectRows,if_pos h]\n  · simp only [selectTree,selectRows,if_neg h]\n\n#print axioms members_selectTree");
 add("Seeds",["P196.W20ScalarT240."+ns+"Guards"],"def seed : List Nat :=\n  "+lit(selection.source21)+"\n\ndef pAt21_0 : List (List Nat) := [seed]\ndef pAt21_1 : List (List Nat) := []");
 function tree(qs){if(!qs.length)return ".empty";const m=Math.floor(qs.length/2);return "(.node "+tree(qs.slice(0,m))+" "+lit(qs[m])+" "+tree(qs.slice(m+1))+")";}
 for(const s of phases.slice(1)){let body="";for(let c=0;c<2;c++)body+="def pTree"+s+"_"+c+" : PrefixTree :=\n  "+tree(rows[s][c])+"\n\ndef pAt"+s+"_"+c+" : List (List Nat) := members pTree"+s+"_"+c+"\n\n";add("Tree"+s,["P196.W20ScalarT240."+ns+"Guards"],body.trim());}
 const app=names=>names.reduceRight((a,n)=>a?n+" ++ ("+a+")":n,""),ands=names=>names.reduceRight((a,n)=>a?"And.intro ("+n+") ("+a+")":n,"");
 let totalParts=0;
 for(let i=0;i<phases.length-1;i++){
  const s=phases[i],n=phases[i+1],single=false,claim=single?"taggedStepClaim":"twoStepClaim",args=single?"c d":"c d e",guards=single?"(targetGuard "+n+")":"(targetGuard "+(s+1)+") (targetGuard "+n+")";
  let body="",parts=[[],[]];
  for(let c=0;c<2;c++)for(let j=0;j<rows[s][c].length;j+=16){
   const name="part"+s+"_"+c+"_"+String(j/16).padStart(3,"0");parts[c].push(name);totalParts++;
   body+="private def "+name+" : List (List Nat) :=\n  "+lists(rows[s][c].slice(j,j+16))+"\n\nprivate theorem "+name+"_step :\n    "+claim+" "+s+" "+(c===0?name:"[]")+" "+(c===1?name:"[]")+" pTree"+n+"_0 pTree"+n+"_1 "+guards+" := by\n  unfold "+claim+"\n  decide +kernel\n\n";
  }
  body+="theorem step"+s+" :\n    "+claim+" "+s+" pAt"+s+"_0 pAt"+s+"_1 pTree"+n+"_0 pTree"+n+"_1 "+guards+" := by\n  intro "+args+"\n  by_cases hc : c.val=0\n";
  for(let c=0;c<2;c++){const names=parts[c],pos=c===0?"if_pos":"if_neg";if(!names.length){body+="  · simp only [selectRows,"+pos+" hc,pAt"+s+"_"+c+",members,List.all_nil]\n";continue;}
   body+="  · have partition : pAt"+s+"_"+c+"="+app(names)+" := by rfl\n    simp only [selectRows,"+pos+" hc,partition,List.all_append,Bool.and_eq_true]\n    exact "+ands(names.map(name=>"by simpa only [selectRows,"+pos+" hc] using ("+name+"_step "+args+")"))+"\n";
  }
  body+="\n#print axioms step"+s;add("Step"+s,["P196.W20ScalarT240."+ns+(s===21?"Seeds":"Tree"+s),"P196.W20ScalarT240."+ns+"Tree"+n],body);
  partsMeta.push({phase:s,target:n,kind:single?"single":"two-step",parts:parts.map(x=>x.length),source_rows:rows[s].map(x=>x.length),target_rows:rows[n].map(x=>x.length)});
 }
 expect(files.length===26,"26 sources");expect(files.every(f=>!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(f.text.replace(/#print axioms/g,""))),"proof shortcut");
 return{schema:"P196.preimage-three-row-cut-generated.v1",status:"GENERATED_NOT_INVOKED",namespace:full,files,counts:{sources:26,trees:12,steps:12,two_steps:12,closed_partitions:totalParts,axiom_prints:13,carry_nodes:levels.reduce((a,s)=>a+s.nodes.length,0)},partitions:partsMeta,rows_by_phase_and_carry:rows};
}
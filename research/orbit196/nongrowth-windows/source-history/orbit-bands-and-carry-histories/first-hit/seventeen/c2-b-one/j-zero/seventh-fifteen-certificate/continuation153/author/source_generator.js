(() => {
const data=load("j0:seventh-fifteen-certificate-data");
const H=eval("("+load("common:identity-function")+")");
const ns="Actual196C2BOneJZeroSeventhFifteenCertificate";
const stem="P196."+ns;
const lit=p=>"["+p.join(",")+"]";
const rows=data.rows;
const bykey=new Map(rows.map((r,i)=>[r.prefix.join(","),i]));
const rowName=i=>"dead"+String(i).padStart(3,"0");
const chunkName=i=>"chunk"+String(i).padStart(2,"0")+"_rows_dead";
const projection=i=>chunkName(Math.floor(i/32))+".2".repeat(i%32)+".1";
const head=(imports,comment)=>imports.map(x=>"import "+x).join("\n")+"\n\n/-!\n"+comment+"\n-/\nnamespace "+ns+"\n\nopen SevenColumn\nopen Actual196SourceNineE8TwoThreeFifthCertificate\nopen Actual196SourceNineE8ThirdTwelveCertificate\n\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 20000\nset_option maxHeartbeats 4000000\n\n";
const all=[],checks=[];
const count=Math.ceil(rows.length/32);
for(let c=0;c<count;c++){
 const start=c*32,end=Math.min(start+32,rows.length);
 const imports=c===0?["P196.Actual196SourceNineE8ThirdTwelveCertificate"]:[stem+"Chunk"+String(c-1).padStart(2,"0")];
 let s=head(imports,"One ordered part of the saved 253-row seven-column certificate.\nThe accepted SevenAncestorDead framework is imported unchanged.\nThe new root is [2,8,7,2,3,9,15]. Every predecessor remains in the\noriginal complete prefixPredecessors relation, including both modes.\nEach displayed equality is a new kernel obligation. No inverse search\nor earlier row proof is performed by this source.");
 const decls=[];
 for(let i=start;i<end;i++){
   const r=rows[i],names=r.predecessors.map(p=>{
     const j=bykey.get(p.join(","));
     if(j===undefined||j>=i||rows[j].rank>=r.rank)throw Error("unavailable predecessor "+i);
     return j>=start?rowName(j):projection(j);
   });
   checks.push({row:i,rank:r.rank,prefix:r.prefix,predecessors:r.predecessors,child_indices:r.predecessors.map(p=>bykey.get(p.join(","))),dependency_order:true});
   let body="private theorem "+rowName(i)+" : SevenAncestorDead "+lit(r.prefix)+" := by\n"+
     "  apply SevenAncestorDead.step\n  · unfold BreaksSevenReflection\n    decide +kernel\n"+
     "  · intro s hs\n    have htable : prefixPredecessors "+lit(r.prefix)+" = "+
     "["+r.predecessors.map(lit).join(",")+"] := by\n      decide +kernel\n"+
     "    rw [htable] at hs\n";
   if(!names.length)body+="    exact False.elim (List.not_mem_nil hs)\n";
   else{
     body+="    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs\n";
     body+="    rcases hs with "+names.map(()=>"rfl").join(" | ")+"\n";
     body+=names.length===1?"    exact "+names[0]+"\n":names.map(n=>"    · exact "+n+"\n").join("");
   }
   s+=body+"\n";decls.push({name:rowName(i),visibility:"private",header:"private theorem "+rowName(i)+" : SevenAncestorDead "+lit(r.prefix),complete_declaration:body});
 }
 const type=rows.slice(start,end).map(r=>"SevenAncestorDead "+lit(r.prefix)).join(" ∧\n    ")+" ∧ True";
 const name=chunkName(c);
 const body="theorem "+name+" :\n    "+type+" := by\n  exact ⟨"+Array.from({length:end-start},(_,j)=>rowName(start+j)).join(",")+",True.intro⟩\n";
 s+=body+"\n#print axioms "+name+"\n\nend "+ns+"\n";
 decls.push({name,visibility:"public",header:"theorem "+name+" :\n    "+type,full_type:type,complete_declaration:body});
 const module=stem+"Chunk"+String(c).padStart(2,"0");
 const audit="import "+module+"\n\nopen Actual196SourceNineE8ThirdTwelveCertificate\n\nset_option autoImplicit false\nset_option Elab.async false\nset_option pp.deepTerms true\nset_option pp.maxSteps 1000000\n\nexample :\n    "+type+" :=\n  "+ns+"."+name+"\n\n#check "+ns+"."+name+"\n#print axioms "+ns+"."+name+"\n";
 all.push({module,source:H(s),complete_source:s,imports,namespace:ns,declarations:decls,ordered_public_endpoints:[ns+"."+name],audit:{pin:H(audit),complete_source:audit},native_status:"NEVER_STARTED",technical_exports_zero_mathematical_credit:1});
}
const last=stem+"Chunk"+String(count-1).padStart(2,"0");
let agg=head([last],"The single new seven-column root assembled from the saved 253 rows.\nAll 252 complete ordered predecessor occurrences are retained.\nThe accepted reflection/descent framework is reused without a new proof.");
const name="two_eight_seven_two_three_nine_fifteen_dead";
const type="SevenAncestorDead "+lit(data.root);
const body="theorem "+name+" : "+type+" := by\n  exact "+projection(bykey.get(data.root.join(",")))+"\n";
agg+=body+"\n#print axioms "+name+"\n\nend "+ns+"\n";
const audit="import "+stem+"\n\nopen Actual196SourceNineE8ThirdTwelveCertificate\n\nset_option autoImplicit false\nset_option Elab.async false\nset_option pp.deepTerms true\nset_option pp.maxSteps 1000000\n\nexample : "+type+" :=\n  "+ns+"."+name+"\n\n#check "+ns+"."+name+"\n#print axioms "+ns+"."+name+"\n";
all.push({module:stem,source:H(agg),complete_source:agg,imports:[last],namespace:ns,declarations:[{name,visibility:"public",header:body.split(" := by")[0],full_type:type,complete_declaration:body}],ordered_public_endpoints:[ns+"."+name],audit:{pin:H(audit),complete_source:audit},native_status:"NEVER_STARTED",technical_exports_zero_mathematical_credit:1});
const actualns="Actual196C2BOneJZeroSeventhFifteenObstruction",module="P196."+actualns;
const imports=["P196.Actual196SourceNineE8ThirdTwelveRestriction",stem];
const actualname="actual_two_eight_seven_two_three_nine_fifteen_impossible";
const actualbody="theorem "+actualname+"\n    (t L : Nat) (d : Nat → Nat) (hL : 7 ≤ L)\n    (hd : Canonical (orbit 196 t) d L)\n    (hp : wordPrefix (columnSum d L) 7 = [2,8,7,2,3,9,15]) : False := by\n  exact Actual196SourceNineE8ThirdTwelveRestriction.seven_ancestor_dead_actual_impossible\n    "+ns+"."+name+" t L d hL hd hp\n";
const actual=imports.map(x=>"import "+x).join("\n")+"\n\n/-!\nAn actual canonical row cannot have the single displayed seven-column prefix.\nThis is a direct consumer of the new complete finite certificate and the\naccepted actual-orbit soundness theorem. No additional age hypothesis or\noriginal FirstHitSegment entrance is assumed or claimed.\n-/\nnamespace "+actualns+"\n\nopen Lychrel196 DecimalDigits SevenColumnProjection\n\nset_option autoImplicit false\nset_option Elab.async false\n\n"+actualbody+"\n#print axioms "+actualname+"\n\nend "+actualns+"\n";
const actualtype="∀ (t L : Nat) (d : Nat → Nat), 7 ≤ L →\n  Canonical (orbit 196 t) d L →\n  wordPrefix (columnSum d L) 7 = [2,8,7,2,3,9,15] → False";
const actualaudit="import "+module+"\n\nopen Lychrel196 DecimalDigits SevenColumnProjection\n\nset_option autoImplicit false\nset_option Elab.async false\nset_option pp.deepTerms true\nset_option pp.maxSteps 1000000\n\nexample : "+actualtype+" :=\n  "+actualns+"."+actualname+"\n\n#check "+actualns+"."+actualname+"\n#print axioms "+actualns+"."+actualname+"\n";
all.push({module,source:H(actual),complete_source:actual,imports,namespace:actualns,declarations:[{name:actualname,visibility:"public",header:actualbody.split(" := by")[0],full_type:actualtype,complete_declaration:actualbody}],ordered_public_endpoints:[actualns+"."+actualname],audit:{pin:H(actualaudit),complete_source:actualaudit},native_status:"NEVER_STARTED",technical_exports_zero_mathematical_credit:0});
store("j0:seventh-fifteen-new-sources",all);
store("j0:seventh-fifteen-row-bindings",checks);
return {sources:all.map(s=>({module:s.module,...s.source,exports:s.ordered_public_endpoints})),rows:checks.length,kernel_decisions:checks.length*2};
})()
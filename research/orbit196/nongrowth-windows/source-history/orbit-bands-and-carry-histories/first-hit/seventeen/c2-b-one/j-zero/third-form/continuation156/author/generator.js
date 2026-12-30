(() => {
const H=eval("("+load("common:identity-function")+")");
const data=load("j0:case3-certificate-data");
const ns="Actual196C2BOneJZeroCaseThreeCertificate",stem="P196."+ns;
const lit=p=>"["+p.join(",")+"]";
const head=(imports,comment)=>imports.map(x=>"import "+x).join("\n")+"\n\n/-!\n"+comment+"\n-/\nnamespace "+ns+"\n\nopen SevenColumn\nopen Actual196SourceNineE8HighFourthCertificate\nopen Actual196SourceNineE8TwoThreeFifthCertificate\nopen Actual196SourceNineE8ThirdTwelveCertificate\n\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 20000\nset_option maxHeartbeats 4000000\n\n";
const all=[],bindings=[];
const groups={};
for(const [tag,kind,frame,definition] of [
 ["six","Six","SixAncestorDead","BreaksSixReflection"],
 ["seven","Seven","SevenAncestorDead","BreaksSevenReflection"]]){
 const rows=data[tag].rows,bykey=new Map(rows.map((r,i)=>[r.prefix.join(","),i]));
 const rowName=i=>tag+"_dead"+String(i).padStart(3,"0");
 const chunkName=i=>tag+"_chunk"+String(i).padStart(2,"0")+"_rows_dead";
 const projection=i=>chunkName(Math.floor(i/32))+".2".repeat(i%32)+".1";
 const count=Math.ceil(rows.length/32);
 for(let c=0;c<count;c++){
  const start=c*32,end=Math.min(start+32,rows.length);
  const module=stem+kind+"Chunk"+String(c).padStart(2,"0");
  const imports=c===0?
   [tag==="six"?"P196.Actual196SourceNineE8HighFourthCertificate":"P196.Actual196SourceNineE8ThirdTwelveCertificate"]:
   [stem+kind+"Chunk"+String(c-1).padStart(2,"0")];
  let s=head(imports,tag==="six"?
   "One ordered part of 73 six-column rows selected from the already saved e769 relation.\nNo inverse search is repeated. Each new kernel equality retains the complete\nprefixPredecessors list, including growing and nongrowing alternatives.":
   "One ordered part of the saved 173-row seven-column relation for the third j0 form.\nAll nine roots [11,8,9,5,12,9,x], 9 <= x <= 17, retain their complete\nprefixPredecessors lists. The accepted reflection/descent framework is unchanged.");
  if(tag==="six")s=s.replace("open Actual196SourceNineE8TwoThreeFifthCertificate\nopen Actual196SourceNineE8ThirdTwelveCertificate\n","");
  else s=s.replace("open Actual196SourceNineE8HighFourthCertificate\n","");
  const decls=[];
  for(let i=start;i<end;i++){
   const r=rows[i],children=r.predecessors.map(p=>{
    const j=bykey.get(p.join(","));
    if(j===undefined||j>=i||rows[j].rank>=r.rank)throw Error("non-topological "+tag+" "+i);
    return j>=start?rowName(j):projection(j);
   });
   const body="private theorem "+rowName(i)+" : "+frame+" "+lit(r.prefix)+" := by\n"+
    "  apply "+frame+".step\n  · unfold "+definition+"\n    decide +kernel\n"+
    "  · intro s hs\n    have htable : prefixPredecessors "+lit(r.prefix)+" = "+
    "["+r.predecessors.map(lit).join(",")+"] := by\n      decide +kernel\n"+
    "    rw [htable] at hs\n"+
    (children.length?"    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs\n"+
     "    rcases hs with "+children.map(()=>"rfl").join(" | ")+"\n"+
     (children.length===1?"    exact "+children[0]+"\n":children.map(n=>"    · exact "+n+"\n").join("")):
     "    exact False.elim (List.not_mem_nil hs)\n");
   s+=body+"\n";
   decls.push({name:rowName(i),private:true,header:body.split(" := by")[0],complete_text:body,full_type:frame+" "+lit(r.prefix)});
   bindings.push({group:tag,index:i,rank:r.rank,prefix:r.prefix,predecessors:r.predecessors,child_indices:r.predecessors.map(p=>bykey.get(p.join(","))),child_terms:children});
  }
  const type=rows.slice(start,end).map(r=>frame+" "+lit(r.prefix)).join(" ∧\n    ")+" ∧ True",name=chunkName(c);
  const body="theorem "+name+" :\n    "+type+" := by\n  exact ⟨"+Array.from({length:end-start},(_,j)=>rowName(start+j)).join(",")+",True.intro⟩\n";
  s+=body+"\n#print axioms "+name+"\n\nend "+ns+"\n";
  decls.push({name,private:false,header:body.split(" := by")[0],complete_text:body,full_type:type});
  const audit="import "+module+"\n\nopen "+(tag==="six"?"Actual196SourceNineE8HighFourthCertificate":"Actual196SourceNineE8ThirdTwelveCertificate")+"\n\nset_option autoImplicit false\nset_option Elab.async false\nset_option pp.deepTerms true\nset_option pp.maxSteps 1000000\n\nexample :\n    "+type+" :=\n  "+ns+"."+name+"\n\n#check "+ns+"."+name+"\n#print axioms "+ns+"."+name+"\n";
  all.push({module,namespace:ns,source:H(s),complete_source:s,imports,declarations:decls,ordered_public_endpoints:[ns+"."+name],audit:{...H(audit),complete_text:audit},native_status:"NEVER_STARTED",technical_exports_zero_mathematical_credit:true});
 }
 groups[tag]={rows,bykey,count,projection};
}
const imports=[stem+"SixChunk02",stem+"SevenChunk05"];
let agg=head(imports,"The two exact root conjunctions used by the guarded third-form actual obstruction.\nAll displayed row proofs are assembled from the nine earlier chunks; no table\nis recomputed here. The actual-time and reflection frameworks are unchanged.");
const decls=[],auditParts=[],endpoints=[];
for(const [tag,name,frame] of [["six","case_three_six_alternatives_dead","SixAncestorDead"],["seven","case_three_seven_roots_dead","SevenAncestorDead"]]){
 const roots=data[tag].roots,g=groups[tag];
 const type=roots.map(p=>frame+" "+lit(p)).join(" ∧\n    ")+" ∧ True";
 const terms=roots.map(p=>g.projection(g.bykey.get(p.join(","))));
 const body="theorem "+name+" :\n    "+type+" := by\n  exact ⟨"+terms.join(",")+",True.intro⟩\n";
 agg+=body+"\n";decls.push({name,private:false,header:body.split(" := by")[0],complete_text:body,full_type:type});endpoints.push(ns+"."+name);
 auditParts.push("example :\n    "+type+" :=\n  "+ns+"."+name+"\n\n#check "+ns+"."+name+"\n#print axioms "+ns+"."+name+"\n");
}
agg+=endpoints.map(n=>"#print axioms "+n.slice(ns.length+1)).join("\n")+"\n\nend "+ns+"\n";
const audit="import "+stem+"\n\nopen Actual196SourceNineE8HighFourthCertificate\nopen Actual196SourceNineE8ThirdTwelveCertificate\n\nset_option autoImplicit false\nset_option Elab.async false\nset_option pp.deepTerms true\nset_option pp.maxSteps 1000000\n\n"+auditParts.join("\n");
all.push({module:stem,namespace:ns,source:H(agg),complete_source:agg,imports,declarations:decls,ordered_public_endpoints:endpoints,audit:{...H(audit),complete_text:audit},native_status:"NEVER_STARTED",technical_exports_zero_mathematical_credit:true});
store("j0:case3-table-sources",all);store("j0:case3-table-bindings",bindings);
return {sources:all.map(s=>({module:s.module,...s.source,exports:s.ordered_public_endpoints})),rows:bindings.length,kernel_decisions:bindings.length*2};
})()
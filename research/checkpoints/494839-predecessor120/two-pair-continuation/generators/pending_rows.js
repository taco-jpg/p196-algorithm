function phase53PendingRows(plan) {
const ns=Array.from({length:19},(_,i)=>i),out=[];
for(const r of plan.rows.filter(r=>r.phase===53&&!(r.y===10&&r.z===4&&r.x<=9))){
 const {phase:t,y,z,x,name,endpoint}=r;
 const bs=ns.map(w=>"private theorem literal_"+t+"_"+y+"_"+z+"_"+x+"_"+w+" : coverB "+t+" "+y+" "+z+" "+x+" "+w+"=true := by\n  decide +kernel\n\n#print axioms literal_"+t+"_"+y+"_"+z+"_"+x+"_"+w);
 bs.push("theorem "+endpoint+" : ∀ w : Fin 19,\n    coverB "+t+" "+y+" "+z+" "+x+" w.val=true := by\n  intro w\n  have hw := w.isLt\n  have hc : "+ns.map(i=>"w.val="+i).join(" ∨ ")+" := by omega\n  rcases hc with "+ns.map(i=>"h"+i).join(" | ")+"\n"+ns.map(i=>"  · simpa only [h"+i+"] using literal_"+t+"_"+y+"_"+z+"_"+x+"_"+i).join("\n"));
 const text="import P196.W20ScalarT240.Terminal53ResidualFirstLeaf\n\n/-! Incremental fixed-x reconstruction of one original residual certificate\nfrom238990d8ac619d25cf8e1be7ff3a5a845d982a34. Exactly nineteen literal w\ninstances are proof obligations for("+t+","+y+","+z+",x="+x+"). Definitions are\nimported unchanged from the original successful first-leaf object.\nNo transition census, phase identification, or feasibility converse. -/\nnamespace W20ScalarT240.Outer53ResidualCover\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 8000000\nset_option maxRecDepth 100000\n\n"+bs.join("\n\n")+"\n\n#print axioms "+endpoint+"\nend W20ScalarT240.Outer53ResidualCover\n";
 out.push({name,text,prior_plan_row:r});
}
if(out.length!==28)throw Error("wrong pending count");
return out;
}

function phase53ConsumerReassembly(plan,original) {
 const ns=Array.from({length:19},(_,i)=>i),edits=[];
 for(const [t,y,z] of [[53,10,4],[53,14,11],[133,10,4],[133,14,11],[213,10,4],[213,14,11]]){
  const name="check_"+t+"_"+y+"_"+z,start=original.indexOf("private theorem "+name+" ");
  const end=original.indexOf("\nprivate theorem ",start+1);
  if(start<0||end<0)throw Error("missingcheck "+name);
  const old=original.slice(start,end),sig=old.slice(0,old.indexOf(":= by")+5);
  const body=t===53?
   "\n  intro x w\n  have hx := x.isLt\n  have hc : "+ns.map(i=>"x.val="+i).join(" ∨ ")+" := by omega\n  rcases hc with "+ns.map(i=>"h"+i).join(" | ")+"\n"+ns.map(i=>"  · simpa only [h"+i+"] using check_53_"+y+"_"+z+"_x"+i+" w").join("\n")+"\n":
   "\n  intro x w\n  rw [CyclicPrefixPortTransport.coverB_"+t+"_eq_53]\n  exact check_53_"+y+"_"+z+" x w\n";
  edits.push({label:name,old,new:sig+body});
 }
 const first=original.indexOf("private theorem check_53_10_4 "),oldPrefix=original.slice(0,first);
 const rows=plan.rows.filter(r=>r.phase===53);if(rows.length!==38)throw Error("wrongrowcount");
 const newPrefix=rows.map(r=>"import "+r.module).join("\n")+
"\nimport P196.W20ScalarT240.CyclicPrefixPortTransport\n\n/-! Reassembly of the original two-pair residual claims from unchanged\nphase53 fixed-x endpoints and the proved port-transport equalities.\nOriginal author: https://github.com/taco-jpg/p196-algorithm/issues/505#issuecomment-8073202684\nOriginal source: 238990d8ac619d25cf8e1be7ff3a5a845d982a34.\nThe original residual/cover definitions are imported from FirstLeaf;\nactual rows and inward carries remain distinct across all three laps.\nThis source is uncompiled until every pending phase53 row is certified. -/\nnamespace W20ScalarT240.Outer53ResidualCover\nopen ExceptionalPrefix CyclicPrefixPhysical\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 8000000\nset_option maxRecDepth 100000\n\n";
 edits.unshift({label:"imports-and-exact-common-definitions",old:oldPrefix,new:newPrefix});
 let text=original;for(const e of edits){if(text.split(e.old).length!==2)throw Error("nonunique "+e.label);text=text.replace(e.old,e.new);}
 let inv=text;for(const e of [...edits].reverse()){if(inv.split(e.new).length!==2)throw Error("nonuniqueinverse "+e.label);inv=inv.replace(e.new,e.old);}
 if(inv!==original)throw Error("wholeinverse");
 return{text,edits};
}

function buildDelta(codes) {
 const boundary=c=>{const w=Math.floor(c/100);return [512,256,128,64,32,16,8,4,1].map(b=>(w&b)?1:0).concat([Math.floor(c%100/10),c%10]);};
 const records=codes.map((c,i)=>({canonical:c,name:"delta"+String(i).padStart(2,"0"),boundary:boundary(c)}));
 const tree=xs=>xs.length===1?".leaf "+xs[0].name:".branch "+xs[Math.floor(xs.length/2)].canonical+" ("+tree(xs.slice(0,Math.floor(xs.length/2)))+") ("+tree(xs.slice(Math.floor(xs.length/2)))+")";
 const proof=xs=>xs.length===1?xs[0].name+"_closed":"⟨"+proof(xs.slice(0,Math.floor(xs.length/2)))+", "+proof(xs.slice(Math.floor(xs.length/2)))+"⟩";
 const lines=["import P196.W20ScalarT240.ClockZeroFiveRowSelectedCellFinite","",
 "namespace W20ScalarT240.ClockZeroFiveRowCellFinite",
 "set_option autoImplicit false","set_option Elab.async false","set_option maxHeartbeats 8000000","set_option maxRecDepth 100000",""];
 for(const r of records){lines.push("def "+r.name+" : Boundary := ⟨"+r.boundary.join(", ")+"⟩",
 "theorem "+r.name+"_closed : CaseClosed "+r.name+" := by","  unfold CaseClosed","  decide +kernel","");}
 lines.push("def deltaTree : CaseTree := "+tree(records),"",
 "theorem delta_tree_closed : deltaTree.AllClosed := by","  exact "+proof(records),"",
 "def extendedCellB (z : Boundary) : Bool := selectedCellB z || deltaTree.contains z","",
 "theorem extended_cell_closed (z : Boundary) (hz : extendedCellB z = true) : CaseClosed z := by",
 "  simp only [extendedCellB, Bool.or_eq_true] at hz","  rcases hz with hbase | hdelta",
 "  · exact CaseTree.membership_closed selectedTree selected_tree_closed z hbase",
 "  · exact CaseTree.membership_closed deltaTree delta_tree_closed z hdelta","",
 "#print axioms delta_tree_closed","#print axioms extended_cell_closed",
 "end W20ScalarT240.ClockZeroFiveRowCellFinite","");
 return {module:"P196.W20ScalarT240.ClockZeroFiveRowDeltaCellFinite",text:lines.join("\n"),records};
}
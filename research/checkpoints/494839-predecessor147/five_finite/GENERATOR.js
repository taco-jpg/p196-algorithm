function generateFiveRowSelectedCases(records,groupSize){
 const fmt=b=>"⟨"+b.join(", ")+ "⟩",pad=(n,w)=>String(n).padStart(w,"0"),files=[],groups=[];
 function tree(rs,leaf){if(rs.length===1)return leaf(rs[0]);const m=Math.floor(rs.length/2);return{expr:".branch "+rs[m].canonical+" ("+tree(rs.slice(0,m),leaf).expr+") ("+tree(rs.slice(m),leaf).expr+")",proof:"⟨"+tree(rs.slice(0,m),leaf).proof+", "+tree(rs.slice(m),leaf).proof+"⟩"};}
 for(let start=0;start<records.length;start+=groupSize){
  const part=pad(groups.length,2),rows=records.slice(start,start+groupSize),namespace="W20ScalarT240.ClockZeroFiveRowCellFinite.Part"+part,module="P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart"+part;
  let text="import P196.W20ScalarT240.ClockZeroFiveRowCellCasesTree\n\nnamespace "+namespace+"\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 12000000\nset_option maxRecDepth 100000\n\n";
  rows.forEach((r,j)=>{const n=pad(start+j,4);r.lean_local="b"+n;r.lean_theorem="case"+n+"_closed";text+="def b"+n+" : Boundary := "+fmt(r.boundary)+"\n\ntheorem case"+n+"_closed : CaseClosed b"+n+" := by\n  unfold CaseClosed\n  decide +kernel\n\n";});
  const tr=tree(rows,r=>({expr:".leaf "+r.lean_local,proof:r.lean_theorem}));
  text+="def tree : CaseTree :=\n  "+tr.expr+"\n\ntheorem tree_closed : tree.AllClosed := by\n  exact "+tr.proof+"\n\n#print axioms tree_closed\nend "+namespace+"\n";
  files.push({module,path:module.replaceAll(".","/")+".lean.txt",text});groups.push({part,module,canonical:rows[0].canonical,start,count:rows.length,rows});
 }
 const tr=tree(groups,g=>({expr:"Part"+g.part+".tree",proof:"Part"+g.part+".tree_closed"}));
 let text=groups.map(g=>"import "+g.module).join("\n")+"\n\nnamespace W20ScalarT240.ClockZeroFiveRowCellFinite\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\n\ndef selectedTree : CaseTree :=\n  "+tr.expr+"\n\ntheorem selected_tree_closed : selectedTree.AllClosed := by\n  exact "+tr.proof+"\n\ndef selectedCellB (z : Boundary) : Bool := selectedTree.contains z\n\ntheorem selected_cell_impossible (z : Boundary)\n    (hz : selectedCellB z = true) (q : Fin 19) (Hn hn bn gn kn : Fin 2)\n    (hcell : cellB z q.val Hn.val hn.val bn.val gn.val kn.val = true) : False := by\n  exact closed_impossible z\n    (CaseTree.membership_closed selectedTree selected_tree_closed z hz)\n    q Hn hn bn gn kn hcell\n\n#print axioms selected_tree_closed\n#print axioms selected_cell_impossible\nend W20ScalarT240.ClockZeroFiveRowCellFinite\n";
 files.push({module:"P196.W20ScalarT240.ClockZeroFiveRowSelectedCellFinite",path:"P196/W20ScalarT240/ClockZeroFiveRowSelectedCellFinite.lean.txt",text});
 return{files,groups:groups.map(g=>({part:g.part,module:g.module,start:g.start,count:g.count,first_code:g.canonical})),records};
}
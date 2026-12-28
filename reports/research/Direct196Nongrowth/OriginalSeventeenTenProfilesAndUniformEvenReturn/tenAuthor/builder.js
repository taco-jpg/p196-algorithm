function build(I) {
  function leaf(d) {
    const lines = [
      "have hV : v = "+d.v+" := by simpa only [hUeq, hUAeq] using hUV",
      "have hR : r = "+d.r+" := Nat.add_right_cancel",
      "  (show r + 20 = "+d.r+" + 20 by simpa only [hV, hVAeq] using hVR)",
      "have hG : g = "+d.g+" := Nat.add_right_cancel",
      "  (show g + 20 = "+d.g+" + 20 by simpa only [hR, hRAeq] using hRG)"
    ];
    if(d.kind==="nine") {
      lines.push("exact False.elim (hNotNine hG)");
      return lines;
    }
    lines.push("have hPorts := "+(d.kind==="low"?"hSmall":"hLarge")+" (by rw [hG]; decide)");
    if(d.kind==="low")
      lines.push("have hE : e = "+d.e+" := by simpa only [hG] using hPorts.2.2");
    else {
      lines.push("have hE : e = "+d.e+" := Nat.add_right_cancel");
      lines.push("  (show e + 1 = "+d.e+" + 1 by simpa only [hG] using hPorts.2.2)");
    }
    if(typeof d.outcome==="string") {
      const n={excluded_eight:"hNotEight",excluded_twelve:"hNotTwelve",excluded_thirteen:"hNotThirteen"}[d.outcome];
      if(!n)throw Error("Invalid excluded leaf");
      lines.push("exact False.elim ("+n+" hE)");
    } else {
      lines.push("unfold FourthProfiles");
      let term="(by simp only [hUeq, hV, hR, hG, hE, hUAeq, hVAeq, hRAeq, hPorts.1, hPorts.2.1])";
      if(d.outcome<9)term="Or.inl "+term;
      for(let k=0;k<d.outcome;k++)term="Or.inr ("+term+")";
      lines.push("exact "+term);
    }
    return lines;
  }
  const vars=["u","ua","va","ra"];
  const cases=["hU","hUACases","hVACases","hRACases"];
  const facts=["hUeq","hUAeq","hVAeq","hRAeq"];
  const values=[[7,8],[0,1],[0,1],[0,1]];
  function tree(level,rows) {
    if(level===4) {
      if(rows.length!==1)throw Error("Leaf is not singleton");
      return leaf(rows[0]);
    }
    const lines=["rcases "+cases[level]+" with "+facts[level]+" | "+facts[level]];
    for(const value of values[level]) {
      const child=tree(level+1,rows.filter(r=>r[vars[level]]===value));
      lines.push("· "+child[0]);
      for(const line of child.slice(1))lines.push("  "+line);
    }
    return lines;
  }
  const casesProof=I.case_helper_header+tree(0,I.leaf_descriptors).map(s=>"  "+s).join("\n")+"\n";
  const source=I.header+I.literal_helpers.map(x=>x.raw.trim()+"\n\n").join("")+
    I.new_helpers.trim()+"\n\n"+I.profiles_def.trim()+"\n\n"+
    casesProof+"\n"+I.public_header+I.public_body+
    "\n#print axioms "+I.endpoint+"\nend "+I.module+"\n";
  const audit="import "+I.module+"\n"+I.audit_open+
    "set_option autoImplicit false\nset_option Elab.async false\n\n"+
    I.public_header.replace("theorem "+I.endpoint,"example")+" := by\n"+
    "  exact "+I.module+"."+I.endpoint+" "+I.callers.join(" ")+"\n\n"+
    "#print axioms "+I.module+"."+I.endpoint+"\n";
  return {source,audit,case_proof:casesProof};
}

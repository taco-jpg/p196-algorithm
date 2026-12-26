function review213Repairs(inv,U){
 const c=[];const ck=(name,ok,details)=>{c.push({name,pass:!!ok,...(details===undefined?{}:{details})});if(!ok)throw new Error(name);};
 const id=x=>U.rawIdentity(U.utf8Encode(x)).computed_git_blob;
 ck("Two exact original failures only",inv.files.length===2);
 for(const f of inv.files){
  let t=f.before;ck("Exactly one proof-local stage "+f.name,f.stages.length===1);
  const st=f.stages[0];ck("Actual original source identity "+f.name,id(t)===st.before_git_blob);
  ck("One occurrence "+f.name,st.positions.length===1&&t.indexOf(st.old)===t.lastIndexOf(st.old));
  for(const p of [...st.positions].sort((a,b)=>b-a)){ck("Original context "+f.name,t.slice(p,p+st.old.length)===st.old);t=t.slice(0,p)+st.new+t.slice(p+st.old.length);}
  ck("Whole selected source "+f.name,t===f.after&&id(t)===st.after_git_blob);
  for(const p of [...st.positions].sort((a,b)=>b-a)){ck("Selected inverse context "+f.name,t.slice(p,p+st.new.length)===st.new);t=t.slice(0,p)+st.old+t.slice(p+st.new.length);}
  ck("Whole inverse "+f.name,t===f.before);
  const controls=s=>s.split("\n").filter(l=>/^(?:import |set_option |#print axioms )/.test(l));
  ck("Imports options and audits unchanged "+f.name,JSON.stringify(controls(f.before))===JSON.stringify(controls(f.after)));
  const headers=s=>[...s.matchAll(/^(?:(?:private |protected |noncomputable )*)(?:theorem|lemma)\s+[^\n]+[\s\S]*?(?= := by| :=\n| := )/gm)].map(m=>m[0]);
  ck("All theorem headers unchanged "+f.name,JSON.stringify(headers(f.before))===JSON.stringify(headers(f.after)),{count:headers(f.after).length});
  ck("No proof holes or alternate trust primitive "+f.name,!/\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by)\b/.test(f.after));
 }
 const [a,b]=inv.files;
 ck("Boolean repair exactly one rfl",a.stages[0].new===a.stages[0].old+"  rfl\n");
 ck("Arithmetic private statement retained",b.stages[0].old.split(" := by")[0]===b.stages[0].new.split(" := by")[0]);
 ck("Bounded residue and zero quotient normalization",b.stages[0].new.includes("simp only [Nat.add_zero, Nat.mod_eq_of_lt hsmall] at he")&&b.stages[0].new.includes("rw [hc0] at hb")&&b.stages[0].new.includes("rw [Nat.mod_eq_of_lt hxsmall] at he"));
 return{schema:"p196-root179-independent-original213-two-repair-checks-v1",status:"PASS_SOURCE_ONLY_NATIVE_PENDING",checks_passed:c.length,checks:c};
}

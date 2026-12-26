function validate(i,H,D) {
 const out=[]; const add=(name,pass)=>out.push({name,pass:!!pass});
 const s=i.source,clean=H.stripLeanCommentsAndStrings(s),prefix="UniformCapLeftTailDynamics.PhaseFortyThreeSevenSevenNoEight.";
 add("subject SHA",H.sha256(s)===i.author.source.sha256);
 add("subject Git blob",H.gitBlobOfText(s,H.utf8)===i.author.source.git_blob_sha);
 add("subject bytes",H.utf8(s).length===i.author.source.bytes);
 add("no proof holes or new axioms",!(/\b(sorry|admit|axiom|opaque|unsafe)\b/.test(clean)));
 const names=[...clean.matchAll(/^(?:private\s+)?theorem\s+([A-Za-z0-9_]+)/gm)].map(x=>x[1]);
 add("nine exact declared bodies",JSON.stringify(names.map(x=>prefix+x))===JSON.stringify(i.author.proof_inventory));
 const audits=[...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>prefix+x[1]);
 add("five exact audits",JSON.stringify(audits)===JSON.stringify(i.author.expected_audits));
 add("two definitions",[...clean.matchAll(/^(?:def|abbrev)\s/gm)].length===2);
 add("two unchanged direct imports",JSON.stringify([...s.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]))===JSON.stringify(["P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSevenPreimages","P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeFiveFollowing"]));
 for(const [opt,v]of [["autoImplicit","false"],["Elab.async","false"],["maxRecDepth","10000"],["maxHeartbeats","4000000"]])add("source option "+opt,s.includes("set_option "+opt+" "+v));
 for(const b of i.author.dependency_bindings){
  const source=Object.values(i.pool).find(t=>H.sha256(t)===b.sha256);
  add("full direct supplier present "+b.filename,typeof source==="string");
  if(typeof source!=="string")continue;
  add("supplier bytes "+b.filename,H.utf8(source).length===b.bytes);
  add("supplier Git "+b.filename,H.gitBlobOfText(source,H.utf8)===b.git_blob_sha);
 }
 for(const c of i.contracts){
  add("complete contract hash "+c.name,H.sha256(c.text)===c.sha256);
  if(i.pool[c.module]){
   add("direct declaration exact "+c.name,D(i.pool[c.module],c.name,c.kind)===c.text);
   add("direct defining source pin "+c.name,H.sha256(i.pool[c.module])===c.source_sha256);
  }else{
   add("explicit retained source basis "+c.name,!!c.read_basis);
  }
 }
 for(const r of i.retention){
  add("unchanged caller "+r.newName,r.unchanged_binders);
  add("literal whole parent "+r.newName,r.literal_whole_parent_first);
  add("exact whole-parent constructor "+r.newName,r.parent_constructor);
 }
 for(const t of i.layouts)add("complete actual record "+t.name,t.count===t.expected);
 const rows=(src,name)=>{
  const b=H.stripLeanCommentsAndStrings(D(src,name,"body"));
  return b.slice(b.indexOf(":=")+2).trim().split(/\s+∨\s+(?=\()/).map(x=>x.replace(/\s/g,""));
 };
 const oldRows=rows(i.parent,"SevenSevenPhase42Rows"),newRows=rows(s,"SevenSevenPhase42RefinedRows");
 add("six old correlated rows",oldRows.length===6);
 add("five surviving correlated rows",newRows.length===5);
 add("only fourth row removed",JSON.stringify(newRows)===JSON.stringify(oldRows.filter((_,j)=>j!==3)));
 add("removed actual row",oldRows[3]==="(l=14∧c=4∧t=0∧n=8∧r=0)");
 const raw=D(s,"phase40_four_tail_reverse_one","body");
 for(const span of ["phase40AfterFourteen B=(4::R)++[10]","phase40AfterFourteen (9::D)=4::F","phase52FifteenResidual (9::D)=5::F","F=R++[10]","phase52_nine_five_following D R hD hR hmap52","exact ⟨hmap,hraw.2.2⟩"])add("exact residual reuse "+span,raw.includes(span));
 add("both zero-add simplifications",raw.includes("Nat.add_zero,Nat.zero_add"));
 add("safe head membership",raw.includes("hB b List.mem_cons_self"));
 add("nil source explicit",raw.includes("| nil =>"));
 const actual=D(s,"seven_seven_actual_no_eight","body");
 add("actual C orientation retained",actual.includes("hmap40.trans (congrArg (fun X : List Nat => X++[10]) hC40actual)"));
 add("same physical double tails",actual.includes("phase42_head7_no_eight B40 (Q 41).tail.tail")&&actual.includes("(Q 42).tail.tail (Q 43).tail.tail hB hmapActual hpre"));
 const join=D(s,"phase42_head7_no_eight","body");
 add("same following carry contradiction",join.includes("hone.2.symm.trans hzero"));
 add("whole raw preimage retained",join.includes("exact ⟨hkeep,hfacts⟩"));
 for(const u of i.standard_usage)add("retained reviewed standard usage "+u.name,!!u.exact_direct_header||u.prior_full_source_usage.length>0);
 add("complete666 peer SHA",H.sha256(i.parent_peer)==="dc6f26eccd2f21af45866089ee1341709e64f7c2059705ac7a8fb753ad9956c5");
 add("complete666 peer exact subject",JSON.parse(i.parent_peer).subject.sha256===H.sha256(i.parent));
 add("complete86d peer SHA",H.sha256(i.raw_peer)==="3c6d4f563d5c77ffe10073dd1fdf8d1c89a6a582bd02a9195a94f5f94bf5a11c");
 add("complete86d peer exact subject",JSON.parse(i.raw_peer).subject.sha256===H.sha256(i.raw_source));
 add("nine independent body findings",i.findings.length===9&&i.findings.every(x=>x.status==="PASS_FULL_BODY"));
 add("source excluded from native624",i.author.native_authority.new_source_in_native624===false);
 return {status:out.every(x=>x.pass)?"PASS":"FAIL",checks:out.length,failed:out.filter(x=>!x.pass),results:out,method:"INDEPENDENT_TEXT_HASH_API_PRESERVATION_ONLY_NO_PROOF_OR_SCALAR_EXECUTION"};
}

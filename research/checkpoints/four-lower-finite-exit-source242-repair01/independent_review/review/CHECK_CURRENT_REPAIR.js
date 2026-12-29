return function review242Repair(H,R) {
 const rows=[],add=(id,v)=>rows.push({id,pass:v===true}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pin=(a,b)=>["bytes","sha256","git_blob_sha1","mode"].every(k=>a[k]===b[k]);
 const d=JSON.parse(R["SOURCE_REPAIR.json"]),leaf=JSON.parse(R["ORIGINAL_FAILURE_LEAF.json"]),old=JSON.parse(R.prior_source_peer);
 const expected=[
 {label:"Expose the existing successor index alias before rewriting the three incompatible scalar alternatives",before:"  · have exactRow : T j=9 ∧ R j=9 ∧ Q j=18 ∧ a=1 ∧ b=0 ∧ c=0 := by",after:"  · change U j=9 at uNine\n    have exactRow : T j=9 ∧ R j=9 ∧ Q j=18 ∧ a=1 ∧ b=0 ∧ c=0 := by"},
 {label:"Use the available Nat reflexivity theorem at the finite induction base exit",before:"      · refine ⟨start,le_rfl,exit.1,?_,?_,exit⟩",after:"      · refine ⟨start,Nat.le_refl start,exit.1,?_,?_,exit⟩"}
 ];
 add("baseline whole pin",pin(H.fingerprint(R.baseline),d.original));
 add("candidate whole pin",pin(H.fingerprint(R.candidate),d.candidate));
 add("full audit whole pin",pin(H.fingerprint(R.audit),d.audit));
 add("exact two intended edits",same(d.edits,expected));
 let forward=R.baseline;
 for(let i=0;i<d.edits.length;i++){const e=d.edits[i];add("unique forward "+i,forward.split(e.before).length-1===1);forward=forward.replace(e.before,e.after);}
 add("whole forward",forward===R.candidate);
 let inverse=R.candidate;
 for(let i=d.edits.length-1;i>=0;i--){const e=d.edits[i];add("unique inverse "+i,inverse.split(e.after).length-1===1);inverse=inverse.replace(e.after,e.before);}
 add("whole inverse",inverse===R.baseline);
 add("exact +37 bytes",H.fingerprint(R.candidate).bytes-H.fingerprint(R.baseline).bytes===37);
 function declarations(s){
  const ms=[...s.matchAll(/^(?:(private)\s+)?(theorem|def)\s+([A-Za-z_][A-Za-z0-9_]*)/gm)];
  return ms.map((m,i)=>{const block=s.slice(m.index,i+1<ms.length?ms[i+1].index:s.length),at=block.indexOf(":=");if(at<0)throw Error("No declaration body");return {name:m[3],private:!!m[1],kind:m[2],header:block.slice(0,at),block};});
 }
 const a=declarations(R.baseline),b=declarations(R.candidate);
 add("same 26 declarations",a.length===26&&b.length===26&&same(a.map(x=>x.name),b.map(x=>x.name)));
 for(let i=0;i<a.length;i++)add("unchanged header:"+a[i].name,a[i].header===b[i].header);
 const changed=a.filter((x,i)=>x.block!==b[i].block).map(x=>x.name);
 add("only two original proof bodies changed",same(changed,["lower_four_raw_step","same_lower_four_low010_has_finite_matched_exit"]));
 for(let i=0;i<a.length;i++)if(!changed.includes(a[i].name))add("unchanged declaration:"+a[i].name,a[i].block===b[i].block);
 const imports=s=>s.split("\n").filter(x=>/^import /.test(x));
 add("same sole accepted import",same(imports(R.baseline),["import OneEightLow111FourMiddleSuccessor"])&&same(imports(R.candidate),imports(R.baseline)));
 const commands=s=>s.split("\n").filter(x=>/^#(?:check|print)/.test(x));
 add("four source commands exact",commands(R.candidate).length===4&&same(commands(R.candidate),commands(R.baseline)));
 add("four full literal commands retained",commands(R.audit).length===4);
 const arity=h=>{
  const head=h.replace(/^(?:private\s+)?(?:theorem|def)\s+[A-Za-z_][A-Za-z0-9_]*/,"");
  let n=0,i=0;
  while(i<head.length){while(/\s/.test(head[i]||"")&&i<head.length)i++;if(head[i]===":")break;
   if(head[i]!=="(")throw Error("Unexpected explicit binder");
   let j=i+1,depth=1;for(;j<head.length&&depth;j++){if(head[j]==="(")depth++;else if(head[j]===")")depth--;}
   const body=head.slice(i+1,j-1),names=body.slice(0,body.indexOf(":")).trim().split(/\s+/);
   if(!names.every(x=>/^[A-Za-z_][A-Za-z0-9_]*$/.test(x)))throw Error("Unexpected binder names");
   n+=names.length;i=j;
  }
  return n;
 };
 const pubs=b.filter(x=>x.kind==="theorem"&&!x.private),lits=declarations(R.audit).filter(x=>x.kind==="theorem"&&!x.private);
 add("two current public17 headers retained",pubs.length===2&&same(pubs.map(x=>arity(x.header)),[17,17]));
 add("two full literal17 headers retained",lits.length===2&&same(lits.map(x=>arity(x.header)),[17,17]));
 add("prior132/20 source authority reused",old.actual_current_comparisons===132&&old.manual_assessments===20);
 add("prior source authority exact baseline/audit",pin(old.source,d.original)&&pin(old.full_literal_audit,d.audit));
 add("source contains no introduced proof escapes",!/\b(?:sorry|admit|axiom|unsafe)\b/.test(d.edits.map(x=>x.after).join("\n")));
 add("existing local j definition retained",R.candidate.includes("  let j := i+1"));
 add("uNine alias normalized before scalar cases",R.candidate.indexOf("change U j=9 at uNine")<R.candidate.indexOf("    have exactRow :"));
 add("existing qualified Nat.le_refl precedent retained",R.baseline.includes("exact finite (W-i) i (Nat.le_refl _) state")&&R.candidate.includes("exact finite (W-i) i (Nat.le_refl _) state"));
 add("four rendered actual error headers",R["ORIGINAL_COMPILE.log"].split("\n").filter(x=>/^OneEightLow111FourLowerFiniteExit\.lean:\d+:\d+: error:/.test(x)).length===4);
 add("three alias error contexts retained",["small.left","twelve.left","fourteen.left"].every(x=>R["ORIGINAL_COMPILE.log"].includes(x)));
 add("actual unknown le_rfl retained",R["ORIGINAL_COMPILE.log"].includes("error: unknown identifier 'le_rfl'"));
 add("failed elaboration sorryAx is evidence only",R["ORIGINAL_COMPILE.log"].includes("sorryAx")&&!R.candidate.includes("sorryAx"));
 add("complete rendered excerpt equals published compile",leaf.log_excerpt===R["ORIGINAL_COMPILE.log"]&&leaf.excerpt_truncated===false);
 add("2386 reported raw versus2385 rendered qualified",leaf.source_log_bytes_read===2386&&leaf.source_log_bytes_total===2386&&H.fingerprint(R["ORIGINAL_COMPILE.log"]).bytes===2385);
 add("actual failed leaf retained",leaf.returncode===1&&leaf.status==="FAILED_ACTUAL_STAGE"&&leaf.stage_elapsed_seconds==="25.850446370");
 const logLine=R["ORIGINAL_JOB.log"].split("\n").find(x=>x.includes(" P196_LEAF_FAILURE "));
 const jobLeaf=JSON.parse(logLine.slice(logLine.indexOf(" P196_LEAF_FAILURE ")+19));
 add("job hook whole value equals published leaf",same(jobLeaf,leaf));
 add("actual artifact tuple retained",d.original_native.run_id===52635306326&&d.original_native.job_id===162883485765&&d.original_native.head==="a3f8f5f48b821b93f422e0b7fb6698e18e2248e7"&&d.original_native.artifact_id===18191919254);
 add("job binds artifact bytes/hash",R["ORIGINAL_JOB.log"].includes("Final size is 1510639 bytes")&&R["ORIGINAL_JOB.log"].includes(d.original_native.artifact_sha256));
 const donor=JSON.parse(R.actual_donor_admission);
 add("actual accepted sole donor authority retained",donor.module==="OneEightLow111FourMiddleSuccessor"&&donor.component_status==="ROOT_ADMITTED_ACTUAL_COMPILE_DEFAULT_SAME_OBJECT_REPLAY_FULL_LITERAL_AUDIT");
 return {schema:"p196-cap-source242-repair01-current-checks-v1",comparisons:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,rows,
 scope:"Only actual-error two-proof repair. Prior132/20 reused; unchanged full literal not re-expanded. Rendered log never treated as raw2386B.",
 execution:{source_native:0,provider:0,old_source_suites:0,author_checks:0,ref_mutations:0}};
};
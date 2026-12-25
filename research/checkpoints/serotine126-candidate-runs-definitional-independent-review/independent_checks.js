function reviewCandidateRuns(input, pin) {
  const {oldSource,newSource,oldAudit,newAudit,officialOption,originalFailure,priorReview,diagnosis,delta} = input;
  const checks = [];
  const check = (name, ok, evidence) => checks.push({name,pass:!!ok,evidence});
  const expected = {
    old:{bytes:111094,sha256:"8414b3c900d155e3b5305ab0d2d38305ff264781ecba995096766c759693ab9b",git_blob_sha1:"74cd100e37194a25aaaa711b19e1412e0b88b8ea"},
    source:{bytes:111100,sha256:"b10a7bd1b2bcbb263f1f870afaa63ef17652705fc75b191d9024c10bf9814918",git_blob_sha1:"3161e64e215eddd67feac7f784a953690a58a91f"},
    audit:{bytes:639,sha256:"a1ca9af6a946741cb2235cbd8b2e799fdfbdc48c1c4c1be8a6a5a108e91cb0cc",git_blob_sha1:"67fc343c43cbe7a074062fa330e27af5f0d950eb"},
    option:{bytes:16935,sha256:"30d4a04ea0bffa84993cbe85ee6b353e8cede569f3294f8550e7ec73201ab941",git_blob_sha1:"dc9f2f9d763f7d146d90d5e28fbdc50f7361de25"}
  };
  const samePin=(a,b)=>["bytes","sha256","git_blob_sha1"].every(k=>a[k]===b[k]);
  check("old source exact three-part identity",samePin(pin(oldSource),expected.old),pin(oldSource));
  check("repaired source exact three-part identity",samePin(pin(newSource),expected.source),pin(newSource));
  check("expanded audit exact three-part identity",samePin(pin(newAudit),expected.audit),pin(newAudit));
  check("official Option exact three-part identity",samePin(pin(officialOption),expected.option),pin(officialOption));
  check("one source patch only",delta.patches.length===1,delta.patches.length);
  const patch=delta.patches[0];
  const count=(s,t)=>s.split(t).length-1;
  check("old patch occurs exactly once",count(oldSource,patch.before)===1,count(oldSource,patch.before));
  check("new patch occurs exactly once",count(newSource,patch.after)===1,count(newSource,patch.after));
  check("whole-source forward reconstruction",oldSource.replace(patch.before,patch.after)===newSource,"exact strings");
  check("whole-source inverse reconstruction",newSource.replace(patch.after,patch.before)===oldSource,"exact strings");
  check("inserted text is exactly final rfl",patch.after===patch.before+"  rfl\n",patch.after.slice(patch.before.length));
  check("exact six-byte size increase",pin(newSource).bytes-pin(oldSource).bytes===6,6);
  check("old and new audits byte-identical",oldAudit===newAudit,pin(newAudit));
  const declarations=s=>{
    const re=/^(?:(?:private|protected|noncomputable|unsafe)\s+)*(?:structure|inductive|def|theorem|lemma|abbrev|instance)\s+([A-Za-z0-9_'.]+)/gm;
    const starts=[...s.matchAll(re)];
    return starts.map((m,i)=>({name:m[1],text:s.slice(m.index,starts[i+1]?.index??s.length)}));
  };
  const od=declarations(oldSource), nd=declarations(newSource);
  check("334 declarations on each side",od.length===334&&nd.length===334,{old:od.length,new:nd.length});
  check("ordered declaration names unchanged",JSON.stringify(od.map(x=>x.name))===JSON.stringify(nd.map(x=>x.name)),nd.length);
  const changed=nd.filter((x,i)=>x.text!==od[i].text).map(x=>x.name);
  check("only candidate_runs declaration changed",JSON.stringify(changed)==='["candidate_runs"]',changed);
  check("333 complete declarations unchanged",nd.filter((x,i)=>x.text===od[i].text).length===333,333);
  const block=(ds,n)=>ds.find(x=>x.name===n)?.text;
  const oldRun=block(od,"candidate_runs"),newRun=block(nd,"candidate_runs");
  check("candidate_runs exact proof delta",oldRun.replace(patch.before,patch.after)===newRun,{oldBytes:pin(oldRun).bytes,newBytes:pin(newRun).bytes});
  check("candidate_runs statement unchanged",oldRun.slice(0,oldRun.indexOf(":="))===newRun.slice(0,newRun.indexOf(":=")),"same x/code and full equality");
  check("candidate definition unchanged",block(od,"candidate")===block(nd,"candidate"),pin(block(nd,"candidate")));
  check("noncomputable candidate retained",block(nd,"candidate").startsWith("noncomputable def candidate "),"noncomputable retained");
  check("Quad/cut/step/withPrefix unchanged",["Quad","cut","step","withPrefix"].every(n=>block(od,n)===block(nd,n)),"four complete definitions");
  check("all nine hop definitions unchanged",Array.from({length:9},(_,i)=>"hop"+i).every(n=>block(od,n)===block(nd,n)),"hop0..hop8");
  check("all ten run definitions unchanged",Array.from({length:10},(_,i)=>"run"+i).every(n=>block(od,n)===block(nd,n)),"run0..run9");
  check("all nine clock bits in actual candidate retained",[...block(nd,"candidate").matchAll(/let q[1-9] ← step q[0-8] ([01]) \(cut code ([0-8])\)/g)].map(m=>m[1]).join("")==="010100100","literal chain");
  check("prefix guards preserved exactly",JSON.stringify([...block(nd,"candidate").matchAll(/withPrefix q([1-6]) (\d+) (\d+) (\d+)/g)].map(m=>m.slice(1)))===JSON.stringify([["1","14","8","18"],["2","5","13","17"],["3","11","7","16"],["4","2","9","14"],["5","5","9","9"],["6","11","9","9"]]),"same six guards");
  check("run5 captures SAME row-six fourth",block(nd,"run5").includes("(hop5 q (cut code 5)).bind (fun r => run6 r.d r code)"),"r.d retained through run6..9");
  check("terminal guard and returned row-six value preserved",block(nd,"candidate").includes("if q9.a ≤ 9 ∧ q9.b ≤ 9 ∧ q9.c ≤ 9 ∧ q9.d ≤ 9 then\n    some q6.d"),"same final condition and return");
  const linesMatching=(s,re)=>s.split("\n").filter(l=>re.test(l));
  check("import list byte-identical",JSON.stringify(linesMatching(oldSource,/^import /))===JSON.stringify(linesMatching(newSource,/^import /)),linesMatching(newSource,/^import /));
  check("all options byte-identical",JSON.stringify(linesMatching(oldSource,/^set_option /))===JSON.stringify(linesMatching(newSource,/^set_option /)),linesMatching(newSource,/^set_option /));
  check("original resource options retained",newSource.includes("set_option maxRecDepth 100000\nset_option maxHeartbeats 16000000"),"no limit increase");
  check("public candidate_support entire block unchanged",block(od,"candidate_support")===block(nd,"candidate_support"),pin(block(nd,"candidate_support")));
  const publicType=block(nd,"candidate_support").split("theorem candidate_support")[1].split(":= by")[0].trim();
  const auditType=newAudit.split("example ")[1].split(":=")[0].trim();
  check("full public type is 213 UTF-8 bytes",pin(publicType).bytes===213,pin(publicType));
  check("full audit example type byte-identical",publicType===auditType,pin(auditType));
  check("full type equals genuine prior review",publicType===priorReview.full_public_type,priorReview.full_public_type_bytes);
  check("audit applies four arguments in exact order",newAudit.includes("  candidate_support x code u h\n"),["x","code","u","h"]);
  check("exact single full source axiom query unchanged",JSON.stringify(linesMatching(oldSource,/^#print axioms /))===JSON.stringify(linesMatching(newSource,/^#print axioms /))&&linesMatching(newSource,/^#print axioms /).length===1,linesMatching(newSource,/^#print axioms /));
  check("audit exact axiom query unchanged",JSON.stringify(linesMatching(oldAudit,/^#print axioms /))===JSON.stringify(linesMatching(newAudit,/^#print axioms /)),"one existing query");
  check("no source sorry/admit/axiom declarations",!/\b(sorry|admit)\b|^\s*axiom\s/m.test(newSource),"source only; failed compiler recovery remains separate");
  check("official protected Option.bind definition inspected",officialOption.includes("protected def bind : Option α → (α → Option β) → Option β\n  | none,   _ => none\n  | some a, f => f a"),"Init/Data/Option/Basic.lean");
  check("official Monad Option bind/pure inspected",officialOption.includes("instance : Monad Option where\n  pure := Option.some\n  bind := Option.bind"),"definitional projection");
  check("prior review authentic source and audit identities",samePin(priorReview.source,expected.old)&&samePin(priorReview.audit,expected.audit),"b98a9bbf exact records");
  check("prior review 78 static checks and no blockers",priorReview.checks_passed===78&&priorReview.checks_failed===0&&priorReview.blockers.length===0,{checks:priorReview.checks_passed,status:priorReview.status});
  check("paired snapshot bound consistently",delta.paired_source_commit==="e7cd65d78f3feeafc754684fa38f3b55f65b0977","actual paired source/audit");
  const f=originalFailure, stages=f.original_records.filter(r=>r.marker==="R95_FOURTH_PRODUCERS4_STAGE");
  const st=stages[0].value, mod="P196.Actual196NongrowthAdjacency.OuterElevenNineFourthColumnClassifier";
  check("actual original run/head/attempt bound",f.original_run.id===51795451310&&f.original_run.head_sha==="d91d6c2fe9ed1260832233ecf5ea91320039ee45"&&f.original_run.run_attempt===1,"actual root-preserved original API");
  check("actual native job failed",f.original_jobs.jobs.some(j=>j.id===160126293706&&j.conclusion==="failure"),"no whole-cohort acceptance");
  check("exactly one compile stage attempted",stages.length===1&&st.name==="01-compile"&&st.kind==="compile"&&st.module===mod,stages.length);
  check("compile actual rc1 non-timeout failure",st.returncode===1&&!st.interrupted&&!st.timed_out&&Math.abs(st.elapsed_seconds-3.690230705)<1e-9,{returncode:st.returncode,elapsed_seconds:st.elapsed_seconds});
  check("original failed classifier source matches baseline",st.source_hashes_before[mod]===expected.old.sha256&&st.source_hashes_after[mod]===expected.old.sha256,"exact old source");
  check("all four target objects remain null before/after",Object.keys(st.object_hashes_before).length===4&&Object.values(st.object_hashes_before).every(x=>x===null)&&Object.values(st.object_hashes_after).every(x=>x===null),"no compiled target object");
  check("accepted-target list empty",Array.isArray(f.accepted_targets)&&f.accepted_targets.length===0,"no acceptance inferred");
  check("repair diagnosis reproduces complete original goal exactly",JSON.stringify(diagnosis.error)===JSON.stringify(f.diagnosis.complete_original_goal),"timestamped original lines");
  const goal=f.diagnosis.complete_original_goal;
  const errors=goal.filter(x=>x.includes("error:"));
  check("sole reported source error is candidate_runs 158:49",errors.length===1&&errors[0].includes(":158:49: error: unsolved goals"),errors);
  check("failed recovery sorryAx retained honestly",goal.some(x=>x.includes("sorryAx"))&&f.diagnosis.accepted_axioms===null,"failure-only output");
  check("source patch contains no tactic or option suppression",patch.after.slice(patch.before.length)==="  rfl\n","definitional closure only");
  return {checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,changed_declarations:changed,full_public_type:publicType,declaration_bindings:nd.map((x,i)=>({name:x.name,unchanged:x.text===od[i].text,old:pin(od[i].text),new:pin(x.text)}))};
}
(I,prior)=>{
 const {H,U}=new Function(I.utility+"return {H,U};")();
 const checks=[];const norm=s=>s.replace(/\s+/g," ").trim();
 const check=(name,ok,details=null)=>{checks.push({name,pass:!!ok,details});if(!ok)throw Error(name);};
 const split=(s,tok)=>{let d=0,a=0,out=[];for(let i=0;i<s.length;i++){const c=s[i];if("([{⟨".includes(c))d++;if(")]}⟩".includes(c))d--;if(d===0&&s.slice(i,i+tok.length)===tok){out.push(s.slice(a,i).trim());a=i+tok.length;i+=tok.length-1;}}out.push(s.slice(a).trim());if(d!==0)throw Error("unbalanced");return out;};
 const pairs=s=>[...s.matchAll(/\(\s*(\[[^\]]*\])\s*,\s*(\[[^\]]*\])\s*\)/g)].map(m=>[JSON.parse(m[1]),JSON.parse(m[2])]);
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const B=I.bodies;
 try{
  if(prior.status!=="FAIL"||prior.checks!==106||prior.records.at(-1).name!=="original8 binders literal"||prior.records.slice(0,-1).some(x=>!x.pass))throw Error("Wrong resume authority");
  checks.push(...prior.records.slice(0,-1).map(x=>({...x,reused_from:"f642b5f087d0fd90c01d3d5a19284d3a3ac6f398"})));
  const oldSig=U.signature(B.parent,"global_not_nine_fifteen_sixteen_first_j_mixed_q");
  const newSig=U.signature(B.caller,"global_not_nine_fifteen_sixteen_first_j_B_compatible");
  check("original8 binders unchanged modulo whitespace",norm(oldSig.binderText)===norm(newSig.binderText));
  check("whole global return inverse modulo whitespace",norm(newSig.returnType.replace("(ActualFirstJMixedQChain t L p ∧ ActualFirstJBCompatibleChain t L p)","ActualFirstJMixedQChain t L p"))===norm(oldSig.returnType));
  check("same global p,L retained",B.caller.includes("obtain ⟨hHead, p, L, hAll⟩")&&B.caller.includes("refine ⟨hHead, p, L,"));
  check("no new original caller B premise",!newSig.binderText.includes("hB")&&!newSig.binderText.includes("wordPrefix"));
  check("source-only qualification explicit",B.caller.includes("original8 import cone remains source-only"));
  for(const row of I.witness.rows){
   const n=row.name.toLowerCase();const match=B.witness.match(new RegExp("def "+n+"Word : List Nat := (\\[[^\\]]*\\])"));
   check("literal physical "+row.name+" word",!!match&&eq(JSON.parse(match[1]),row.word));
   check("literal physical "+row.name+" width",B.witness.includes("Admissible "+row.width+" "+n));
   check("literal physical "+row.name+" terminal",B.witness.includes("carry "+n+" "+row.width+" = "+row.terminal));
  }
  for(const text of ["nextColumns q 23 i = p i","nextColumns p 24 i = o i","nextColumns o 24 i = n i","nextColumns n 25 i = m i"])check("witness full map "+text,B.witness.includes(text));
  check("physical not canonical ancestry",!U.signature(B.witness,"physical_B_configuration").returnType.includes("Canonical"));
  check("saved forward candidate exactly one",I.witness.candidate_count===1&&I.witness.inverse_calls===0&&I.witness.rank_calls===0&&I.witness.census_calls===0);
  check("future runner exact operator-only inverse",B.futureRunner.replaceAll('"operator":388','"operator":370')===B.rootRunner);
  check("exact three operator edits",U.count(B.rootRunner,'"operator":370')===3);
  for(const s of ["REPLAY_LIMIT","CUMULATIVE_LIMIT","STAGE_LIMIT"])check("new explicit cap status "+s,B.futureRunner.includes(s));
  let total=0;
  const failed=I.native.failed;check("first failure exit-9",failed.stages.length===1&&failed.stages[0].exit_code===-9);
  check("first failure no timeout conclusion",failed.stages[0].timed_out===false);
  check("first failure exact charge",failed.active_seconds===18.21268614300061);
  check("first failure empty logs",failed.stages[0].stdout.bytes===0&&failed.stages[0].stderr.bytes===0);
  check("first failure no objects",Object.keys(failed.outputs).length===0);total+=failed.active_seconds;
  for(const [name,r,src,audit] of [
    ["physical profiles",I.native.selected,B.selected,B.selectedAudit],
    ["retained table binding",I.native.table,B.table,B.tableAudit],
    ["physical witness",I.native.witness,B.witness,B.witnessAudit]
  ]){
   check("three native stages "+name,r.status==="THREEPASS_EXACT_SELECTED_TARGET"&&r.stages.length===3);
   check("native source exact "+name,r.selected_source_after.sha256===H.textPin(src).sha256);
   check("native audit exact "+name,r.selected_audit_after.sha256===H.textPin(audit).sha256);
   check("native closure unchanged "+name,r.selected_and_dependency_unchanged===true);
   check("no provider execution "+name,r.accepted_provider_execution===0);
   for(const s of r.stages)check("native bound "+name+"/"+s.name,s.status==="PASS"&&s.exit_code===0&&s.active_seconds<=s.allowed_active_seconds);
   check("same object replay "+name,r.stages[1].same_object_unchanged===true);
   check("full literal audit "+name,r.stages[2].all_axiom_queries_present===true&&r.stages[2].sorryAx_present===false);
   total+=r.active_seconds;
  }
  check("all first failure charges retained",Math.abs(total-I.cumulative)<1e-9);
  check("same family allowance respected",total<=300&&Math.abs(300-total-I.remaining)<1e-9);
  check("no native original8 launch",I.original8_native_calls===0);
  return {schema:"support388-NOPQ-author-comparison-v1",status:"PASS",checks:checks.length,records:checks,
   findings:I.findings,findings_count:I.findings.length,comparison_runs:1,reused_prefix_checks:105,new_checks:checks.length-105,prior_actual_comparisons:2,prior_preexecution_errors:1,
   scope:"Author source/API/history comparison; minimal selected helpers have separately recorded native THREEPASS. Original8 wrapper remains uncompiled.",
   native_family_seconds:total,remaining_seconds:300-total,independent_review:false};
 }catch(e){return {schema:"support388-NOPQ-author-comparison-v1",status:"FAIL",error:String(e),checks:checks.length,records:checks,comparison_runs:1,independent_review:false};}
}
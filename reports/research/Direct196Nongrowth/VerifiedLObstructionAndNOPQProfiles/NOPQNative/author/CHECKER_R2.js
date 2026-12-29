(I)=>{
 const {H,U}=new Function(I.utility+"return {H,U};")();
 const checks=[];const norm=s=>s.replace(/\s+/g," ").trim();
 const check=(name,ok,details=null)=>{checks.push({name,pass:!!ok,details});if(!ok)throw Error(name);};
 const split=(s,tok)=>{let d=0,a=0,out=[];for(let i=0;i<s.length;i++){const c=s[i];if("([{⟨".includes(c))d++;if(")]}⟩".includes(c))d--;if(d===0&&s.slice(i,i+tok.length)===tok){out.push(s.slice(a,i).trim());a=i+tok.length;i+=tok.length-1;}}out.push(s.slice(a).trim());if(d!==0)throw Error("unbalanced");return out;};
 const pairs=s=>[...s.matchAll(/\(\s*(\[[^\]]*\])\s*,\s*(\[[^\]]*\])\s*\)/g)].map(m=>[JSON.parse(m[1]),JSON.parse(m[2])]);
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const B=I.bodies;
 try{
  for(const [k,v] of Object.entries(B))check("exact body pin "+k,eq(H.textPin(v),I.bodyPins[k]));
  for(const k of ["selected","table","witness","caller"]) {
   check("no sorry/axiom/unsafe declaration "+k,!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(B[k].replace(/\/\*[\s\S]*?\*\//g,"")));
  }
  const targets=[
   ["selected","selectedAudit","nongrowing_growing_five_small_profiles",15],
   ["selected","selectedAudit","sixth_profiles_from_retained_B",16],
   ["table","tableAudit","retained_B_sixth_profiles",19],
   ["witness","witnessAudit","physical_B_configuration",0],
   ["caller","callerAudit","actual_chain_B_compatibility",4],
   ["caller","callerAudit","global_not_nine_fifteen_sixteen_first_j_B_compatible",8]
  ];
  const auditIndices={};
  for(const [src,aud,n,arity] of targets){
   const s=U.signature(B[src],n);check("public arity "+n,s.names.length===arity,{names:s.names});
   const ix=auditIndices[aud]||0;auditIndices[aud]=ix+1;
   let z=0;const renamed=B[aud].replace(/\bexample\b/g,()=> "theorem audit_example_"+(z++));
   const a=U.signature(renamed,"audit_example_"+ix);
   check("full audit binders "+n,norm(a.binderText)===norm(s.binderText));
   check("full audit return "+n,norm(a.returnType)===norm(s.returnType));
   check("audit query "+n,B[aud].includes("#print axioms ")&&B[aud].includes("."+n));
   const ad=U.decl(renamed,"audit_example_"+ix);check("audit all operands "+n,norm(ad).includes(n+(s.names.length?" "+s.names.join(" "):"")));
  }
  for(const n of ["nongrowing_growing_five_small_profiles","sixth_profiles_from_retained_B"])
   check("private repair leaves full public proof literal "+n,U.decl(B.selected,n)===U.decl(B.failedSource,n));
  check("private repair exact inverse",B.selected.replace(B.newPrivate,B.oldPrivate)===B.failedSource);
  check("full31 audit literal",B.selectedAudit===B.failedAudit);
  check("preliminary full15 unchanged",U.decl(B.preliminary,"nongrowing_growing_five_small_profiles")===U.decl(B.failedSource,"nongrowing_growing_five_small_profiles").replace("\n\n/-- The original-history B row supplies every bit used by the general profile.\nOnly three current SAME maps and the retained N-to-M fifth value are needed. -/\n",""));
  const np=U.decl(B.selected,"NineProfiles","def");
  const expected=[[10,0,5,0,0],[10,1,6,1,0],[11,2,7,0,0],[11,3,8,1,0],[12,4,9,0,0],[15,10,6,0,1],[15,11,7,1,1],[16,12,8,0,1],[16,13,9,1,1]];
  const parsed=[...np.matchAll(/p = (\d+) ∧ o = (\d+) ∧ n = (\d+) ∧ b = (\d+) ∧ c = (\d+)/g)].map(m=>m.slice(1).map(Number));
  check("all nine correlated profiles literal",eq(parsed,expected));
  check("generic full15 retains free next ports",!U.signature(B.selected,"nongrowing_growing_five_small_profiles").binderText.includes("carry p (W - 1 - i) ="));
  check("full16 has no assumed carry6/7",!U.signature(B.selected,"sixth_profiles_from_retained_B").binderText.match(/carry [pon] [67]/));
  for(const [name,raw,count,current,previous] of [
    ["OP",B.OP,47,[8,14,13,9,4,2],[17,9,7,9,9,5]],
    ["NO",B.NO,23,[17,9,7,9,9,5],[8,7,17,16,18,14]],
    ["MN",B.MN,7,[8,7,17,16,18,14],[16,15,15,14,18,9]]
  ]){
   const ps=pairs(raw);check("saved "+name+" exact size",ps.length===count);
   const chosen=ps.filter(x=>eq(x[1],current));check("saved "+name+" unique B antecedent",chosen.length===1);
   check("saved "+name+" predecessor value",eq(chosen[0][0],previous));
  }
  check("table has no Q assumption",!U.signature(B.table,"retained_B_sixth_profiles").binderText.includes("q"));
  check("three finite checks kernel-only",U.count(B.table,"decide +kernel")===3);
  check("full16 exact table application",norm(B.table).includes("sixth_profiles_from_retained_B p o n W hp ho hn hW hPZero hOGrow hNZero"));
  for(const port of ["hp4","hp5","ho5","hn4","hn5","hm5"])check("prefix-derived "+port,B.table.includes("have "+port+" :")&&B.table.includes("congrArg"));
  const old=U.decl(B.parent,"ActualFirstJMixedQChain","def"),neu=U.decl(B.caller,"ActualFirstJBCompatibleChain","def");
  const marker="\n    Canonical";const oi=old.indexOf(marker);const oldBody=old.slice(oi).trim();
  check("whole70 old payload grouped literally",neu.includes("("+oldBody+") ∧"));
  const outer=split(oldBody,"∧");check("old grouped field count70",outer.length===70);
  const last=outer.at(-1),ii=last.indexOf("\n        Canonical"),oldInner=last.slice(ii,-1).trim();
  check("whole65 selected witness facts literal",neu.includes("("+oldInner+") ∧"));
  check("selected inner field count65",split(oldInner,"∧").length===65);
  const cdecl=U.decl(B.caller,"actual_chain_B_compatibility");
  check("original chain returned unchanged",cdecl.includes("have hOriginal := hChain")&&cdecl.includes("exact ⟨hOriginal,"));
  check("same original branch used",cdecl.includes(":= hFirstQ hFirst"));
  check("no canonical resampling",!cdecl.includes("canonical_exists")&&!cdecl.includes("orbit_positive"));
  check("old inner retained",cdecl.includes("have hInnerOriginal := hInner")&&cdecl.includes("hInnerOriginal, hProfile"));
  check("old outer retained",cdecl.includes("have hAllOriginal := hAll")&&cdecl.includes("hAllOriginal, hNew"));
  for(const x of ["hNewQPhase","hNewQPair","hNewQCols","hqAt","hI021"])check("Q field retained "+x,cdecl.includes(x));
  check("P phase proves same width",cdecl.includes("h8.2.2.2")&&cdecl.includes("hPhaseP.2.2"));
  check("O phase growth derived",cdecl.includes("rcases hNewOPhase with h4 | h17"));
  for(const x of ["hpAt","hoAt","hnAt"])check("canonical admissibility "+x,cdecl.includes("NormalizationBridge.canonical_admissible "+x));
  for(const x of ["hNewPCols i","hNewOCols i","hNewNCols i"])check("same map reused "+x,cdecl.includes(x));
  check("same OP/NO/MN supplied",norm(cdecl).includes("hNewPPair hNewOPair hNewNPair hB"));
  check("retained unified width used",cdecl.includes("[hH0Width]")&&cdecl.includes("[hPhaseP.2.2]"));
  const oldSig=U.signature(B.parent,"global_not_nine_fifteen_sixteen_first_j_mixed_q");
  const newSig=U.signature(B.caller,"global_not_nine_fifteen_sixteen_first_j_B_compatible");
  check("original8 binders literal",oldSig.binderText===newSig.binderText);
  check("whole global return exact inverse",newSig.returnType.replace("(ActualFirstJMixedQChain t L p ∧ ActualFirstJBCompatibleChain t L p)","ActualFirstJMixedQChain t L p")===oldSig.returnType);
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
   findings:I.findings,findings_count:I.findings.length,comparison_runs:1,
   scope:"Author source/API/history comparison; minimal selected helpers have separately recorded native THREEPASS. Original8 wrapper remains uncompiled.",
   native_family_seconds:total,remaining_seconds:300-total,independent_review:false};
 }catch(e){return {schema:"support388-NOPQ-author-comparison-v1",status:"FAIL",error:String(e),checks:checks.length,records:checks,comparison_runs:1,independent_review:false};}
}
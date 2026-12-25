function reviewJoint43(input) {
  const checks = [];
  const record = (id, pass, evidence) => checks.push({id, pass:!!pass, evidence});
  const src=input.source, audit=input.audit, deps=input.dependencies, coverage=input.coverage;
  const full=deps.new_module+"."+deps.new_endpoint;
  const decl=(s,n)=>{const a=s.indexOf("theorem "+n);if(a<0)throw Error("missing declaration "+n);const b=a+("theorem "+n).length;return s.slice(b,s.indexOf(":= by",b));};
  const head=decl(src,deps.new_endpoint), example=audit.indexOf("example");
  const ah=audit.slice(example+7,audit.indexOf(":=",example));
  const digest=s=>input.sha256(input.utf8(s));
  const norm=s=>s.replace(/\b_hterminal\b/g,"hterminal");
  const stripComments=s=>s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
  const clean=stripComments(src);
  record("source_identity",input.utf8(src).length===14304&&digest(src)==="fa80f178dd514c95fa9537f8b5731acc7f60d47ff530537c71ed92cf665ef2bb","Exact immutable source c4748f5c.");
  record("audit_identity",input.utf8(audit).length===5591&&digest(audit)==="0b946a7c41107e1df05433450285fd4be1e37aba104f6e02d2172b59136c6a94","Exact immutable imported audit c4748f5c.");
  record("full_expanded_type_equal",head===ah&&input.utf8(head).length===4922,{bytes:input.utf8(head).length,sha256:digest(head)});
  record("original_eight_arguments_only",head.startsWith(deps.original_premise_block+" :\n    ¬ ("),{common_premises:deps.original_premise_block});
  const imports=[...clean.matchAll(/^import ([^\s]+)$/gm)].map(x=>x[1]);
  record("twelve_exact_imports",JSON.stringify(imports)===JSON.stringify(deps.providers.map(p=>p.module)),imports);
  record("one_endpoint_no_local_math",([...clean.matchAll(/^theorem /gm)].length===1)&&!/^(?:private )?(?:def|abbrev|theorem) /m.test(clean.replace(/^theorem .*$/m,""))&&!/\bomega\b/.test(clean),"One public theorem, zero private declarations, zero omega.");
  record("no_placeholder_or_execution_escape",!/\b(?:sorry|admit|native_decide|axiom|unsafe)\b|^#eval|set_option\s+(?:linter|debug|compiler)/m.test(clean),"No placeholder, new axiom, native_decide, unsafe, #eval, or warning suppression.");
  record("qualified_axiom_queries",clean.includes("#print axioms "+full)&&audit.includes("#print axioms "+full)&&audit.includes("#check "+full),"One original source query; imported full type example plus #check/#print.");
  const auditCall=full+"\n    s L ha hL hclock hheads hthird hterminal";
  record("audit_application_exact_eight",audit.includes(":=\n  "+auditCall),"The exact eight original arguments are supplied positionally.");
  const tupleRE=/\(s 3 = (\d+) ∧ s 4 = (\d+) ∧ \(iterPairs s L 6\)\.2 3 = (\d+) ∧\s*\(iterPairs s L 6\)\.2 4 = (\d+)\)/g;
  const tuples=[...head.matchAll(tupleRE)].map(m=>m.slice(1).map(Number));
  record("forty_three_unique_literal_tuples",tuples.length===43&&new Set(tuples.map(JSON.stringify)).size===43,{count:tuples.length});
  record("inventory_matches_conclusion",JSON.stringify(tuples)===JSON.stringify(coverage.cases.map(c=>c.tuple)),"Only the existing fixed inventory was compared; no orbit/carry enumeration.");
  const rintro=src.match(/  rintro \(([^\n]+)\)/);
  record("complete_disjunction_destructuring",!!rintro&&rintro[1].split(" | ").every((x,i)=>x==="jointCase"+i)&&rintro[1].split(" | ").length===43,"43 distinct names in exact conclusion order.");
  for(const p of deps.providers){
    const s=input.provider_sources[p.key],h=decl(s,p.endpoint),prefix=h.slice(0,h.indexOf("\n    (hs3")>=0?h.indexOf("\n    (hs3"):h.indexOf("\n    (hpair"));
    const originOK=input.utf8(s).length===p.source_bytes&&digest(s)===p.source_sha256&&h===p.public_type;
    record("provider_"+p.key+"_exact_api",originOK&&norm(prefix)===deps.original_premise_block,{module:p.module,endpoint:p.endpoint,source_commit:p.source_commit,full_type_sha256:digest(h),prefix_alpha_only:h.includes("_hterminal")});
    const call="have "+p.local_name+" :=\n    "+p.module+"."+p.endpoint+"\n      s L ha hL hclock hheads hthird hterminal";
    record("provider_"+p.key+"_same_history_application",src.includes(call),{local:p.local_name,arguments:["s","L","ha","hL","hclock","hheads","hthird","hterminal"]});
  }
  const starts=[...src.matchAll(/^  · rcases jointCase(\d+) with /gm)];
  const sourceBranches=starts.map((m,i)=>src.slice(m.index,i+1<starts.length?starts[i+1].index:src.indexOf("\n#print axioms",m.index)).trimEnd()+"\n");
  record("exactly_forty_three_proof_branches",starts.length===43&&starts.every((m,i)=>+m[1]===i),{count:starts.length});
  const results=[],familyCounts={};
  const choose=([x,y,q,v])=>{
    if([2,6].includes(x)&&q===9&&[15,16].includes(v))return "twoSix";
    if([4,8].includes(x)&&q===9&&[6,7,13].includes(v))return "fourEight";
    if([2,6].includes(x)&&q===5&&[4,5].includes(v))return "small45";
    if([2,6].includes(x)&&q===5&&v===18)return "max18";
    if(x===9&&q===5&&v===9)return "nineFive";
    if(x===9&&q===9&&v===7)return "nineNine";
    if(x===9&&y===4&&q===6)return "nineFourSix";
    if(x===6&&y===9&&q===9)return "sixNine";
    if(((x===4&&y===5)||(x===8&&y===15))&&q===9&&v===11)return "residual11";
    if(((x===4&&y===7)||(x===8&&y===17))&&q===9&&v===9)return "residual7";
    if(x===9&&y===6&&q===9&&v===6)return "nineSixSix";
    if(x===9&&y===9&&q===9&&[11,13].includes(v))return "initialNineNine";
    throw Error("No physical implication for tuple "+JSON.stringify([x,y,q,v]));
  };
  for(let i=0;i<tuples.length;i++){
    const tuple=tuples[i],[x,y,q,v]=tuple,family=choose(tuple),p=deps.providers.find(p=>p.key===family);
    const hy=["nineFourSix","sixNine","residual11","residual7","nineSixSix","initialNineNine"].includes(family);
    const hv=!["nineFourSix","sixNine"].includes(family);
    const left=[2,4].includes(x),sum="(Or.in"+(left?"l":"r")+" hx)";
    let body="  · rcases jointCase"+i+" with ⟨hx, "+(hy?"hy":"_")+", hq, "+(hv?"hv":"_")+"⟩\n";
    if(family==="twoSix"){
      body+="    rcases h26 "+sum+" hq with h9 | h14\n";
      for(const n of [9,14])body+="    · exact (by decide : ("+n+" : Nat) ≠ "+v+") (h"+n+".symm.trans hv)\n";
    }else if(family==="fourEight")body+="    exact (h48 "+sum+" hq)."+({6:"1",7:"2.1",13:"2.2"}[v])+" hv\n";
    else if(family==="small45")body+="    exact (hsmall "+sum+" hq)."+(v===4?"1":"2")+" hv\n";
    else if(family==="max18")body+="    exact hmax "+sum+" hq hv\n";
    else if(family==="nineFive")body+="    exact h95 hx hq hv\n";
    else if(family==="nineNine")body+="    exact h99 hx hq hv\n";
    else if(family==="nineFourSix")body+="    exact h946 hx hy hq\n";
    else if(family==="sixNine")body+="    exact h699 hx hy hq\n";
    else if(family==="residual11"||family==="residual7")body+="    exact "+(family==="residual11"?"h4811":"h487")+" (Or.in"+(x===4?"l":"r")+" ⟨hx, hy⟩) hq hv\n";
    else if(family==="nineSixSix")body+="    exact h966 hx hy hq hv\n";
    else if(family==="initialNineNine")body+="    exact (h999 hx hy hq)."+(v===11?"1":"2")+" hv\n";
    const c=coverage.cases[i];
    const pass=sourceBranches[i]===body&&c.complete_branch_source===body&&c.family===family&&c.module===p.module&&c.endpoint===p.endpoint&&c.index===i;
    record("literal_branch_"+i+"_physical_application",pass,{tuple,family,source_branch:sourceBranches[i],independent_expected_branch:body});
    results.push({index:i,tuple,family,module:p.module,endpoint:p.endpoint,pass,complete_branch_source:sourceBranches[i]});
    familyCounts[family]=(familyCounts[family]||0)+1;
  }
  record("family_partition_matches",coverage.family_counts.every(x=>familyCounts[x.family]===x.count)&&Object.values(familyCounts).reduce((a,b)=>a+b,0)===43,familyCounts);
  const numerals=[...src.matchAll(/\(by decide : \((\d+) : Nat\) ≠ (\d+)\)/g)].map(m=>[+m[1],+m[2]]);
  record("sixteen_closed_numeral_inequalities_only",numerals.length===16&&numerals.every(([a,b])=>[9,14].includes(a)&&[15,16].includes(b)&&a!==b),numerals);
  record("no_completeness_premise_or_membership_claim",!/\b(?:154|111|196|Finset|Set|List\.Mem)\b/.test(head),"The type contains the exact physical history hypotheses plus the literal negated disjunction.");
  for(const c of input.corrected){
    const p=deps.providers.find(p=>p.key===c.key),s=input.corrected_sources[c.key],h=decl(s,p.endpoint);
    record("current_"+c.key+"_same_public_type",input.utf8(s).length===c.source_bytes&&digest(s)===c.source_sha256&&h===p.public_type,{source_commit:c.source_commit,source_path:c.source_path,full_type_unchanged:true,review_commit:c.review.commit});
  }
  return {checks,failed:checks.filter(x=>!x.pass),case_results:results,family_counts:familyCounts,source_header:head,audit_header:ah};
}

function checkKSixL437(inputWrapper,U,D,AP) {
  const observations=[];
  const check=(name,condition,detail)=>observations.push({name,pass:!!condition,detail});
  const identity=body=>U.rawIdentity(U.utf8Encode(body,16777216));
  const same=(a,b)=>a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
  const norm=s=>s.replace(/\s+/g," ").trim();
  check("complete_input_identity",same(identity(inputWrapper.body),inputWrapper.record),"Immutable complete direct-body input.");
  const input=JSON.parse(inputWrapper.body),get=k=>input.pool[input.roles[k]];
  check("all_direct_body_identities",Object.entries(input.pool).every(([sha,w])=>sha===w.record.computed_git_blob&&same(identity(w.body),w.record)),"All eighteen direct bodies; no mathematical evaluation.");
  const s=get("source").body,a=get("audit").body,d=D(s,"k_six_prefixes_nongrowing_l_parents"),examples=AP(a);
  check("selected_pair_binding",same(get("source").record,input.selected.source)&&same(get("audit").record,input.selected.audit),"Exact selected source/audit.");
  check("only_canonical_provider_import",s.match(/^import .+$/gm).join("\n")==="import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"&&get("prefix_provider").body.startsWith("import P196.Foundations.LychrelDigitSums\n"),"PrefixObstruction to canonical Foundation.");
  check("full_twelve_arguments",JSON.stringify(d.args)===JSON.stringify(["n","t","hn","ht","l","k","Q","K","hl","hk","hK","hWord"]),"Supplied same witnesses and t>=1.");
  check("full_imported_audit",examples.length===1&&norm(examples[0].header)===norm(d.header)&&norm(examples[0].result)===norm(d.result)&&norm(examples[0].proof)==="by exact k_six_prefixes_nongrowing_l_parents n t hn ht l k Q K hl hk hK hWord","Whole conclusion, not a projection.");
  const balanced=text=>{const stack=[],pairs={")":"(","]":"[","}":"{"};for(const ch of text){if("([{".includes(ch))stack.push(ch);else if(Object.hasOwn(pairs,ch)&&stack.pop()!==pairs[ch])return false;}return stack.length===0;};
  check("balanced_complete_interfaces",balanced(d.type)&&examples.every(e=>balanced(e.header)&&balanced(e.result)),"Complete public and audit delimiters, including all tail disjunctions.");
  check("positive_seed_and_t1",d.proof.includes("have _positiveSeed : 0 < n := hn")&&d.proof.includes("rw [one_step_clock t ht]"),"No stronger age hypothesis.");
  check("complete_map_and_equal_width",d.result.includes("Q = K")&&d.result.includes("∀ a, a < K → nextColumns (columnSum l Q) Q a = columnSum k K a")&&d.proof.includes("hQ5,hZero,hQK,hWidth,hMap,hPorts"),"Full domain output map retained.");
  const map=JSON.parse(get("map").body),donor=get("donor").body;
  check("eight_literal_declarations",map.copies.length===8&&map.copies.every(c=>D(s,c.name).declaration===D(donor,c.name).declaration),"Exact donor text, no old proof invocation.");
  const manual=JSON.parse(get("manual").body);
  for(const m of manual.scalar_assessments){
    const q=D(s,m.name),natGroups=[...q.header.matchAll(/\(([^():]+)\s*:\s*Nat\)/g)].flatMap(x=>x[1].trim().split(/\s+/));
    const bounds=q.header.includes("x ≤ 18")&&q.header.includes("c ≤ 1")&&q.header.includes("b ≤ 1")&&(!natGroups.includes("z")||q.header.includes("z ≤ 1"))&&(!natGroups.includes("p")||q.header.includes("p ≤ 1"));
    check("explicit_scalar_bounds:"+m.name,bounds&&natGroups.length<=4&&q.proof.includes("scalar_bit_cases"),"Coefficient18 and every named carry-bit bound; explicit bit split.");
  }
  check("raw_prefix_growth_domain",D(s,"eight_eight_seventeen_nongrowing").header.includes("3 ≤ N")&&d.proof.includes("previous_width_lower (columnSum l Q) Q K 4 hK hWidth"),"Predecessor width4 before growth exclusion; width5 after equality.");
  check("all_coefficient_bounds_supplied",D(s,"nongrowing_k_six_ports").proof.includes("hq.2.2.1 a (hIndex a ha)")&&[0,1,2,3,4].every(i=>D(s,"nongrowing_k_six_ports").proof.includes("(hBound "+i+" (by decide))")),"Bounds at every coefficient index0..4.");
  check("all_ten_correlated_cases",map.case_table.length===10&&JSON.stringify(map.case_table)===JSON.stringify(manual.case_table)&&d.result.includes("backCarry (columnSum l Q) Q 5 = 0")&&d.result.includes("backCarry (columnSum l Q) Q 5 = 1"),"Ten explicit correlations independently assessed in the manual ledger.");
  check("public_and_assemblies_solver_free",![d.proof,D(s,"eight_eight_seventeen_nongrowing").proof,D(s,"nongrowing_k_six_ports").proof].some(p=>/\bomega\b|\bby_contra\b|\bsorry\b|\badmit\b/.test(p)),"No public/assembly solver or unavailable by_contra.");
  const prior=D(get("initial_source").body,d.name);
  check("public_interface_unchanged_from_first",prior.type===d.type,"Two proof-fragment refinements only.");
  const hist=JSON.parse(get("history").body),ref=JSON.parse(hist.refinement.body);
  check("exact_two_refinement_spans",ref.changes.length===1&&ref.changes[0].occurrences===2&&get("initial_source").body.split(ref.changes[0].find).length===3&&get("initial_source").body.split(ref.changes[0].find).join(ref.changes[0].replacement)===s,"Old complete source and first pair preserved.");
  const inv=JSON.parse(get("inverse").body);let roundtrip=true,stages=0,positions=0;
  for(const pair of inv.pairs)for(const st of pair.stages){
    stages++;positions+=st.positions.length;
    const before=inv.bodies[st.before.computed_git_blob].body,after=inv.bodies[st.after.computed_git_blob].body;
    let out=before;
    for(const p of [...st.positions].sort((x,y)=>y.before_offset-x.before_offset)){if(out.slice(p.before_offset,p.before_offset+p.before.length)!==p.before)roundtrip=false;out=out.slice(0,p.before_offset)+p.after+out.slice(p.before_offset+p.before.length);}
    let back=after;
    for(const p of [...st.positions].sort((x,y)=>y.after_offset-x.after_offset)){if(back.slice(p.after_offset,p.after_offset+p.after.length)!==p.after)roundtrip=false;back=back.slice(0,p.after_offset)+p.before+back.slice(p.after_offset+p.after.length);}
    if(out!==after||back!==before)roundtrip=false;
  }
  check("complete_text_inverse",roundtrip&&inv.pairs.length===2&&stages===3&&positions===4&&Object.keys(inv.bodies).length===4,"Text creation/refinement only; no numeric inverse.");
  check("manual_scope_and_history",manual.scalar_assessments.length===10&&manual.topics.length===18&&hist.author_comparison_invocations_before_intent===0&&hist.native===0&&hist.inverse_enumeration===0&&hist.rank_propagation===0,"Source-only qualification and preparation history.");
  return {schema:"p196.bounded-source-comparison-result.v1",selected:input.selected,input:inputWrapper.record,total:observations.length,passed:observations.filter(o=>o.pass).length,failed:observations.filter(o=>!o.pass),observations,native:0,mathematical_evaluation:0,ancestor_replay:0};
}
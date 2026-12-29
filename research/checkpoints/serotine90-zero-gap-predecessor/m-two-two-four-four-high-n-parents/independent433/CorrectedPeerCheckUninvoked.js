
function norm(s){return String(s).replace(/\s+/g," ").trim();}
function need(condition,message){if(!condition)throw Error(message);}
function uncomment(s){
 let out="",depth=0,line=false,str=false,esc=false;
 for(let i=0;i<s.length;i++){
  const a=s[i],b=s[i+1];
  if(line){if(a==="\n"){line=false;out+="\n";}continue;}
  if(depth){if(a==="/"&&b==="-"){depth++;i++;}else if(a==="-"&&b==="/"){depth--;i++;}else if(a==="\n")out+="\n";continue;}
  if(str){out+=" ";if(esc)esc=false;else if(a==="\\")esc=true;else if(a==='"')str=false;continue;}
  if(a==="-"&&b==="-"){line=true;i++;out+=" ";continue;}
  if(a==="/"&&b==="-"){depth=1;i++;out+=" ";continue;}
  if(a==='"'){str=true;out+=" ";continue;}
  out+=a;
 }
 need(depth===0&&!str,"unterminated comment/string in selected source");
 return out;
}
function balanced(s){
 const pairs={")":"(","]":"[","}":"{","⟩":"⟨"},stack=[];
 for(const c of uncomment(s)){
  if("([{⟨".includes(c))stack.push(c);
  else if(Object.prototype.hasOwnProperty.call(pairs,c))need(stack.pop()===pairs[c],"mismatched delimiter "+c);
 }
 need(stack.length===0,"unclosed delimiters");
 return true;
}
function allContains(body,parts,label){
 for(const part of parts)need(norm(body).includes(norm(part)),label+": missing "+part);
}
function sameIdentity(U,body,record,label){
 const actual=U.rawIdentity(U.utf8Encode(body,33554432));
 U.assertIdentity(actual,record,label);
 return actual;
}
function countOccurrences(body,part){return body.split(part).length-1;}


/* Independent source/API comparison only. No Lean execution or scalar enumeration. */
function compareM2244433(input,U){
  const observations=[];
  const group=(name,run)=>{try{observations.push({name,pass:true,detail:run()});}
    catch(e){observations.push({name,pass:false,error:String(e.message||e)});}};
  const author=JSON.parse(input.author_input.body);
  const pool={...author.pool,...input.additional_pool};
  const B=role=>{const x=pool[input.roles[role]];need(x&&typeof x.body==="string","missing whole role "+role);return x.body;};
  const J=role=>JSON.parse(B(role));
  const parse=Function(B("parser")+";return parseDH16Declaration;")();
  const parseAudits=Function(B("audit_parser")+";return parseZeroSixteenAudits437;")();
  const source=B("source"),audit=B("audit"),donor=B("donor");
  const D=name=>parse(source,name);
  const names=input.expected.public_names,raw=D(names[0]),canonical=D(names[1]);
  const manual=J("peer_manual"),map=J("map");
  group("whole source custody and unchanged first pair",()=>{
    sameIdentity(U,input.author_input.body,input.author_input.record,"whole author input");
    for(const [sha,x] of Object.entries(pool)){
      need(x.record.computed_git_blob===sha,"pool key "+sha);
      sameIdentity(U,x.body,x.record,sha);
    }
    need(Object.keys(pool).length+1===input.whole_direct_body_count,"direct bodies plus complete author-input container");
    for(const role of Object.keys(input.roles))need(pool[input.roles[role]],"role binding "+role);
    const first=J("first"),idx=J("author_index");
    need(first.source.body===source&&first.audit.body===audit,"first selected bodies");
    need(idx.selected.source.computed_git_blob===input.roles.source&&idx.selected.audit.computed_git_blob===input.roles.audit,"author selected pair");
    need(input.selected.source.computed_git_blob===input.roles.source&&input.selected.audit.computed_git_blob===input.roles.audit,"peer selected pair");
    return {whole_bodies:Object.keys(pool).length+1,leaf_bodies:Object.keys(pool).length,author_input_containers:1,source:input.roles.source,audit:input.roles.audit,first_unchanged:true};
  });
  group("full5/full12 interfaces and complete imported audits",()=>{
    const examples=parseAudits(audit);
    need(examples.length===2,"two complete imported audits");
    const expectedArgs=[
      ["q","N","hq","hN","hWord"],
      ["n","t","hn","ht","a","m","N","M","ha","hm","hM","hWord"]
    ];
    const ds=[raw,canonical];
    for(let i=0;i<2;i++){
      need(JSON.stringify(ds[i].args)===JSON.stringify(expectedArgs[i]),"public operands "+names[i]);
      need(norm(ds[i].header)===norm(examples[i].header),"complete audit header "+names[i]);
      need(norm(ds[i].result)===norm(examples[i].result),"complete audit result "+names[i]);
      need(norm(examples[i].proof)===names[i]+" "+expectedArgs[i].join(" "),"ordered audit application "+names[i]);
      need(!/\bomega\b/.test(uncomment(ds[i].proof)),"public solver "+names[i]);
      need(audit.includes("#print axioms "+input.expected.module+"."+names[i]),"complete axioms query "+names[i]);
    }
    balanced(source);balanced(audit);
    const clean=uncomment(source+"\n"+audit);
    need(!/\b(sorry|admit|native_decide|unsafe)\b/.test(clean),"forbidden executable token");
    need(!/^\s*axiom\b/m.test(clean),"new axiom declaration");
    return {arities:[5,12],ordered_arguments:expectedArgs,complete_types:true,delimiters:true,public_solver:0};
  });
  group("literal adapters and accepted inverse API",()=>{
    const imports=[...source.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]);
    need(JSON.stringify(imports)===JSON.stringify(["P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]),"minimal import");
    for(const name of input.expected.copied_names)
      need(D(name).declaration===parse(donor,name).declaration,"literal declaration "+name);
    const inverse=parse(B("prefix_obstruction"),"even_no_overflow_inverse");
    need(JSON.stringify(inverse.args)===JSON.stringify(["q","L","i","a","ha","hi","hc","hl","hh","ho"]),"accepted full10 inverse order");
    allContains(inverse.header,["(hi : i < L)","(hc : carry q L = 0)","(hl : carry q i = 0)","(hh : carry q (L - i) = 0)","(ho : nextColumns q L i = 2 * a)"],"inverse inlets");
    allContains(inverse.result,["q i = a","carry q (i + 1) = 0","carry q (L - 1 - i) = 0"],"inverse outputs");
    return {literal_copies:input.expected.copied_names,inverse_arity:10,accepted_proofs_replayed:0};
  });
  group("bounded universal scalar statements and manual assessment coverage",()=>{
    const facts={
      scalar_growing_two:["x ≤ 18","c ≤ 1","b ≤ 1","c = x / 10","1 = (x + b) / 10","2 + 10 * c = x + 1"],
      scalar_zero_or_nine:["x ≤ 18","c ≤ 1","b ≤ 1","d ≤ 1","c = (x + 1) / 10","b = (x + d) / 10","10 * c = x + b"],
      scalar_third_after_zero:["x ≤ 18","c ≤ 1","b ≤ 1","d ≤ 1","c = x / 10","b = (x + d) / 10","4 + 10 * c = x + b"],
      scalar_third_after_nine:["x ≤ 18","c ≤ 1","d ≤ 1","c = (x + 1) / 10","1 = (x + d) / 10","4 + 10 * (c + 1) = x + 11"],
      scalar_fourth_low:["x ≤ 18","c ≤ 1","b ≤ 1","d ≤ 1","c = x / 10","b = (x + d) / 10","10 * c = x + b"],
      scalar_high_after_zero:["17 ≤ y","x ≤ 18","c ≤ 1","b ≤ 1","c = x / 10","y + 10 * c = x + b"],
      scalar_high_after_nine:["17 ≤ y","x ≤ 18","c ≤ 1","c = (x + 1) / 10","y + 10 * (c + 1) = x + 11"],
      scalar_nongrowing_high:["y = 17 ∨ y = 18","x ≤ 18","c ≤ 1","b ≤ 1","c = x / 10","0 = (x + b) / 10","y + 10 * c = 2 * x + b"]
    };
    const counts=[];
    need(manual.scalar_assessments.length===8,"eight manual implications");
    for(const name of input.expected.scalar_names){
      const d=D(name),m=/^\(([^:]+):\s*Nat\)/.exec(d.header);
      need(m,"first scalar value binders "+name);
      const count=m[1].trim().split(/\s+/).length,assessment=manual.scalar_assessments.find(x=>x.name===name);
      need(assessment&&assessment.nat_values===count&&count<=4,"bounded scalar values "+name);
      need(typeof assessment.assessment==="string"&&assessment.assessment.trim()!=="","manual assessment "+name);
      allContains(d.header,facts[name],"universal scalar inlet "+name);
      counts.push({name,nat_values:count});
    }
    return {scalar_assessments:counts,max_nat_values:4,assignments_executed:0};
  });
  group("both growing second phases and exact current-carry joins",()=>{
    allContains(D("fringe_growing_equation").result,[
      "nextColumns q N i + 10 * (carry q (i + 1) + backCarry q N (i - 1))",
      "q i + q (i - 1) + carry q i + backCarry q N i"
    ],"growing balance");
    allContains(D("fringe_growing_equation").proof,["N - (i - 1) = N - i + 1","next_column_overflow_interior q N i hi0 hi"],"growing index");
    allContains(D("scalar_zero_or_nine").result,["(x = 0 ∧ c = 0 ∧ b = 0)","(x = 9 ∧ c = 1 ∧ b = 1 ∧ d = 1)"],"both second phases");
    allContains(D("growing_third_profile").proof,[
      "scalar_growing_two","scalar_zero_or_nine","scalar_third_after_zero","scalar_third_after_nine",
      "rcases hSecond with ⟨hQ1,hLow2,hBack1⟩ | ⟨hQ1,hLow2,hBack1,hBack2⟩"
    ],"both second branches assembled");
    allContains(D("growing_fourth_profile").result,[
      "(q 3 = 0 ∧ carry q 4 = 0 ∧ backCarry q N 3 = 0)",
      "(q 3 = 9 ∧ carry q 4 = 1 ∧ backCarry q N 3 = 1 ∧ backCarry q N 4 = 1)"
    ],"both fourth phases");
    allContains(D("growing_high_impossible").proof,[
      "scalar_high_after_zero","scalar_high_after_nine","carry_bounded q N hq.2.2.1 5 hN",
      "hq.2.2.1 4 hIndex","fringe_growing_equation q N 4 hq"
    ],"bounded high-tail contradiction");
    need(JSON.stringify(map.growing_proof.second_phases)==="[0,9]","map phase retention");
    return {second_phases:[0,9],fourth_phases:[0,9],current_low_on_rhs:true,free_zero_phase_back4:true};
  });
  group("four inherited inverse calls and complete raw carry correlations",()=>{
    need(countOccurrences(raw.proof,"DecimalPrefixObstruction.even_no_overflow_inverse")===4,"four inherited calls");
    allContains(raw.proof,[
      "q N 0 1 hq (hIndex 0 (by decide)) hZero rfl",
      "(by simpa only [Nat.sub_zero] using hZero) h0",
      "q N 1 1 hq (hIndex 1 (by decide)) hZero hLow1 hBack1 h1",
      "q N 2 2 hq (hIndex 2 (by decide)) hZero hLow2 hBack2 h2",
      "q N 3 2 hq (hIndex 3 (by decide)) hZero hLow3 hBack3 h3",
      "simpa only [backCarry,Nat.sub_sub] using hB4",
      "carry_bounded q N hq.2.2.1 5 hN",
      "carry_bounded q N hq.2.2.1 (N - 5) (Nat.sub_le N 5)",
      "False.elim (growing_high_impossible q N hq hN hGrow hWord)"
    ],"raw exact inlets");
    const expected="carry q N = 0 ∧ q 0 = 1 ∧ q 1 = 1 ∧ q 2 = 2 ∧ q 3 = 2 ∧ carry q 1 = 0 ∧ carry q 2 = 0 ∧ carry q 3 = 0 ∧ carry q 4 = 0 ∧ carry q 5 = 0 ∧ backCarry q N 1 = 0 ∧ backCarry q N 2 = 0 ∧ backCarry q N 3 = 0 ∧ backCarry q N 4 = 0 ∧ ((nextColumns q N 4 = 17 ∧ q 4 = 8 ∧ backCarry q N 5 = 1) ∨ (nextColumns q N 4 = 18 ∧ q 4 = 9 ∧ backCarry q N 5 = 0))";
    need(norm(raw.result)===norm(expected),"complete raw15-field result");
    return {inverse_calls:[[0,1],[1,1],[2,2],[3,2]],raw_fields:15,raw_boundary:"N=5 retained",tail_rows:[[17,8,1],[18,9,0]]};
  });
  group("SAME canonical witnesses, clock and derived equal widths",()=>{
    allContains(canonical.header,[
      "(hn : 0 < n)","(ht : 1 ≤ t)","(ha : Canonical (orbit n (t - 1)) a N)",
      "(hm : Canonical (orbit n t) m M)","(hM : 5 ≤ M)"
    ],"canonical caller");
    allContains(canonical.proof,[
      "have _positiveSeed : 0 < n := hn","rw [one_step_clock t ht]",
      "canonical_next_map n (t - 1) a m N M ha hmNext",
      "output_width (columnSum m M) M hmA hM h0 h1 h2 h3 h4",
      "input_width_eight (columnSum a N) N M hWidth hM9",
      "m_two_two_four_four_high_profile (columnSum a N) N haA hN5 hOutWord",
      "simpa only [nextWidth,hZero,if_pos] using hWidth",
      "simpa only [hMap 4 (hIndex 4 (by decide))] using hRows"
    ],"canonical exact joins");
    allContains(D("output_width").proof,[
      "L = 5 ∨ L = 6 ∨ L = 7 ∨ L = 8 ∨ 9 ≤ L",
      "q 4 = q 0","q 4 = q 1","q 4 = q 2","q 4 = q 3"
    ],"all short widths");
    need(canonical.proof.indexOf("have hN8")<canonical.proof.indexOf("m_two_two_four_four_high_profile"),"source domain established before raw call");
    const expected="9 ≤ M ∧ 9 ≤ N ∧ carry (columnSum a N) N = 0 ∧ N = M ∧ nextWidth (columnSum a N) N = M ∧ (∀ i, i < M → nextColumns (columnSum a N) N i = columnSum m M i) ∧ columnSum a N 0 = 1 ∧ columnSum a N 1 = 1 ∧ columnSum a N 2 = 2 ∧ columnSum a N 3 = 2 ∧ carry (columnSum a N) 1 = 0 ∧ carry (columnSum a N) 2 = 0 ∧ carry (columnSum a N) 3 = 0 ∧ carry (columnSum a N) 4 = 0 ∧ carry (columnSum a N) 5 = 0 ∧ backCarry (columnSum a N) N 1 = 0 ∧ backCarry (columnSum a N) N 2 = 0 ∧ backCarry (columnSum a N) N 3 = 0 ∧ backCarry (columnSum a N) N 4 = 0 ∧ ((columnSum m M 4 = 17 ∧ columnSum a N 4 = 8 ∧ backCarry (columnSum a N) N 5 = 1) ∨ (columnSum m M 4 = 18 ∧ columnSum a N 4 = 9 ∧ backCarry (columnSum a N) N 5 = 0))";
    need(norm(canonical.result)===norm(expected),"complete canonical20-field result");
    return {age_boundary:1,child_initial_width:5,derived_equal_width_minimum:9,canonical_fields:20,same_full_map:true};
  });
  group("complete text construction inverse and retained observation history",()=>{
    const inv=J("inverse"),counts=inv.counts;
    need(JSON.stringify(counts)===JSON.stringify(input.expected.inverse_counts),"declared inverse counts");
    need(inv.pairs.length===2&&inv.versions.length===4,"complete versions and pairs");
    for(const v of inv.versions)sameIdentity(U,v.body,v.record,"inverse version");
    let stages=0;
    for(const p of inv.pairs)for(const s of p.stages){
      stages++;
      sameIdentity(U,s.before.body,s.before.record,"before "+p.path);
      sameIdentity(U,s.after.body,s.after.record,"after "+p.path);
      need(s.before.body.slice(s.position,s.position+s.remove.length)===s.remove,"deleted text "+p.path);
      const forward=s.before.body.slice(0,s.position)+s.insert+s.before.body.slice(s.position+s.remove.length);
      need(forward===s.after.body,"forward text "+p.path);
      need(s.after.body.slice(s.position,s.position+s.insert.length)===s.insert,"inserted text "+p.path);
      const reverse=s.after.body.slice(0,s.position)+s.remove+s.after.body.slice(s.position+s.insert.length);
      need(reverse===s.before.body,"reverse text "+p.path);
    }
    need(stages===3,"three text stages");
    need(inv.pairs[0].stages[0].after.body===B("partial"),"partial draft preserved");
    need(inv.pairs[0].stages[1].after.body===source&&inv.pairs[1].stages[0].after.body===audit,"selected final versions");
    const checks=J("author_checks"),history=J("history");
    need(checks.total===8&&checks.passed===8&&checks.failed===0&&checks.source_comparison_invocations===1,"original author observation record");
    need(checks.new_scalar_assignments===1102&&checks.new_scalar_invocations===1,"original scalar history preserved");
    need(history.source_corrections_after_first===0,"no selected source correction");
    need(input.history.reviewer_preparation.length===1&&input.history.reviewer_preparation[0].comparison_invocations===0,"preparation error preserved");
    return {text_inverse:{pairs:2,stages:3,positions:3,bodies:4},author_history:"8/8 and 1102 assignments retained without replay",preparation_errors:1,selected_corrections:0};
  });
  const failed=observations.filter(x=>!x.pass).length;
  return {schema:"p196-M2244-high-independent433-checks-v1",status:failed?"FAIL":"PASS",
    total:observations.length,passed:observations.length-failed,failed,observations,
    comparison_invocations:1,manual_topics:manual.topics.length,scalar_manual_assessments:8,
    scalar_assignments_executed:0,author_replay:0,ancestor_replay:0,native:0,
    inverse_enumeration:0,rank_propagation:0,source_status:"SOURCE_ONLY_UNCOMPILED"};
}

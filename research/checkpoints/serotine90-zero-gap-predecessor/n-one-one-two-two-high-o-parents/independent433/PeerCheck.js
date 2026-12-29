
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


/* New source/API review only. No scalar assignments, inverse rows or native proofs are evaluated. */
function compareNHighO433(input,U){
  const observations=[];
  const group=(name,fn)=>{try{observations.push({name,pass:true,detail:fn()});}
    catch(e){observations.push({name,pass:false,error:String(e.message||e)});}};
  const author=JSON.parse(input.author_input.body),pool=author.pool;
  const B=role=>{const x=pool[input.roles[role]];need(x&&typeof x.body==="string","missing role "+role);return x.body;};
  const A=role=>{const x=input.additional_bodies[role];need(x&&typeof x.body==="string","missing additional "+role);return x.body;};
  const parse=Function(A("declaration_parser")+";return parseDH16Declaration;")();
  const parseAudits=Function(A("audit_parser")+";return parseZeroSixteenAudits437;")();
  const source=B("source"),audit=B("audit"),donor=B("donor");
  const D=name=>parse(source,name),raw=D(input.expected.public_names[0]),canonical=D(input.expected.public_names[1]);
  const manual=JSON.parse(A("peer_manual")),map=JSON.parse(B("map"));
  group("whole custody and unchanged complete first pair",()=>{
    sameIdentity(U,input.author_input.body,input.author_input.record,"author input container");
    for(const [sha,x] of Object.entries(pool)){
      need(x.record.computed_git_blob===sha,"pool identity key");
      sameIdentity(U,x.body,x.record,sha);
    }
    for(const [role,x] of Object.entries(input.additional_bodies))sameIdentity(U,x.body,x.record,role);
    need(Object.keys(pool).length===input.counts.author_direct_bodies&&Object.keys(input.additional_bodies).length===input.counts.additional_direct_bodies,"direct body accounting");
    need(Object.keys(pool).length+Object.keys(input.additional_bodies).length===input.counts.direct_bodies,"total direct bodies");
    need(input.counts.direct_bodies+1===input.counts.total_whole_bodies&&input.counts.author_input_containers===1,"container accounting");
    const first=JSON.parse(B("first")),index=JSON.parse(A("author_index"));
    need(first.source.body===source&&first.audit.body===audit,"literal first selected pair");
    need(index.selected.source.computed_git_blob===input.selected.source.computed_git_blob&&index.selected.audit.computed_git_blob===input.selected.audit.computed_git_blob,"author final selection");
    return {direct_bodies:input.counts.direct_bodies,author_input_containers:1,total_whole_bodies:input.counts.total_whole_bodies,first_unchanged:true};
  });
  group("complete full5/full12 audits and minimal imports",()=>{
    const examples=parseAudits(audit),ds=[raw,canonical];
    const expectedArgs=[["q","N","hq","hN","hWord"],["n","t","hn","ht","a","m","N","M","ha","hm","hM","hWord"]];
    need(examples.length===2,"two complete audit examples");
    for(let i=0;i<2;i++){
      need(JSON.stringify(ds[i].args)===JSON.stringify(expectedArgs[i]),"full ordered interface "+i);
      need(norm(ds[i].header)===norm(examples[i].header)&&norm(ds[i].result)===norm(examples[i].result),"entire audit type "+i);
      need(norm(examples[i].proof)===input.expected.public_names[i]+" "+expectedArgs[i].join(" "),"complete audit application "+i);
      need(!/\bomega\b/.test(uncomment(ds[i].proof)),"no public arithmetic solver");
      need(audit.includes("#print axioms "+input.expected.module+"."+input.expected.public_names[i]),"qualified axioms query");
    }
    const imports=[...source.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]);
    need(JSON.stringify(imports)===JSON.stringify(["P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]),"one direct import");
    balanced(source);balanced(audit);
    const clean=uncomment(source+"\n"+audit);
    need(!/\b(sorry|admit|native_decide|unsafe)\b/.test(clean)&&!/^\s*axiom\b/m.test(clean),"no proof holes or native tactic");
    return {arities:[5,12],complete_types:true,delimiters:true,public_solver:0,imports};
  });
  group("eight literal declarations and exact growth supplier",()=>{
    for(const name of input.expected.copied_names)
      need(D(name).declaration===parse(donor,name).declaration,"literal donor declaration "+name);
    const existing=parse(B("prefix_obstruction"),"no_overflow_outer_ge_two");
    need(JSON.stringify(existing.args)===JSON.stringify(["q","L","ha","hc"]),"existing full4 order");
    need(norm(existing.result)==="2 ≤ nextColumns q L 0","existing outer lower bound");
    allContains(D("growing_from_first_one").proof,[
      "DecimalPrefixObstruction.no_overflow_outer_ge_two q N hq hZero",
      "bit_one (carry q N)","carry_bounded q N hq.2.2.1 N (Nat.le_refl N)"
    ],"internal growth derivation");
    allContains(D("growing_initial_profile").proof,[
      "next_column_overflow_outer q N hq.1 hGrow",
      "scalar_growing_one (q 0) (carry q 1) hq.2.1 (hDigit 0 (by decide)) (hLowBit 1 (by decide)) hDiv0 hEq0"
    ],"actual leading positivity and bounds");
    allContains(D("fringe_growing_equation").result,[
      "nextColumns q N i + 10 * (carry q (i + 1) + backCarry q N (i - 1))",
      "q i + q (i - 1) + carry q i + backCarry q N i"
    ],"current-carry balance");
    return {literal_copies:8,existing_supplier_arity:4,growth_input_premise:false,current_carry_on_rhs:true,accepted_proof_replay:0};
  });
  group("five universally bounded new scalar statements",()=>{
    const facts={
      scalar_growing_one:["0 < x","x ≤ 18","c ≤ 1","c = x / 10","1 + 10 * c = x + 1"],
      scalar_third_after_zero:["x ≤ 18","c ≤ 1","b ≤ 1","d ≤ 1","c = x / 10","b = (x + d) / 10","2 + 10 * c = x + b"],
      scalar_third_after_nine:["x ≤ 18","c ≤ 1","d ≤ 1","c = (x + 1) / 10","1 = (x + d) / 10","2 + 10 * (c + 1) = x + 11"],
      scalar_tail_after_zero:["y = 8 ∨ y = 9","x ≤ 18","c ≤ 1","b ≤ 1","d ≤ 1","c = x / 10","b = (x + d) / 10","y + 10 * c = x + b"],
      scalar_tail_after_nine:["y = 8 ∨ y = 9","x ≤ 18","c ≤ 1","d ≤ 1","c = (x + 1) / 10","1 = (x + d) / 10","y + 10 * (c + 1) = x + 11"]
    };
    const details=[];
    need(manual.scalar_assessments.length===5,"five manual implications");
    for(const name of input.expected.scalar_names){
      const d=D(name),m=/^\(([^:]+):\s*Nat\)/.exec(d.header);
      need(m,"scalar value binder "+name);
      const count=m[1].trim().split(/\s+/).length,assessment=manual.scalar_assessments.find(x=>x.name===name);
      need(assessment&&assessment.nat_values===count&&count<=5,"bounded scalar input count "+name);
      need(assessment.assessment.trim()!=="","nonempty algebraic assessment "+name);
      allContains(d.header,facts[name],"scalar hypotheses "+name);
      details.push({name,nat_values:count});
    }
    return {assessments:details,max_nat:5,scalar_assignments_executed:0};
  });
  group("factored phase joins and exact free fifth reflected bit",()=>{
    const initial=D("growing_initial_profile"),fourth=D("growing_fourth_profile"),following=D("growing_following_profile");
    allContains(initial.proof,[
      "scalar_zero_or_nine","scalar_third_after_zero","scalar_third_after_nine",
      "rcases hSecond with ⟨hQ1,hLow2,hBack1⟩ | ⟨hQ1,hLow2,hBack1,hBack2⟩"
    ],"both second phases");
    allContains(fourth.result,[
      "(q 3 = 0 ∧ carry q 4 = 0 ∧ backCarry q N 3 = 0)",
      "(q 2 = 11 ∧ q 3 = 9 ∧ carry q 4 = 1 ∧ backCarry q N 3 = 1 ∧ backCarry q N 4 = 1)"
    ],"explicit shared q2 join");
    allContains(following.proof,[
      "scalar_tail_after_zero","scalar_tail_after_nine",
      "carry_bounded q N hq.2.2.1 5 hN",
      "hq.2.2.1 4 hIndex",
      "hDigit hLowBit (hBit 4) (hBit 5) hDiv4 hStep4 hEq4'",
      "hDigit hLowBit (hBit 5) hDiv4 hStep4 hEq4'"
    ],"all actual following bounds");
    const prefix=norm("q 0 = 10 ∧ carry q 1 = 1 ∧"),ir=norm(initial.result);
    need(ir.startsWith(prefix),"initial common prefix");
    const expectedRaw="carry q N = 1 ∧ q 0 = 10 ∧ carry q 1 = 1 ∧ backCarry q N 5 ≤ 1 ∧ "+
      ir.slice(prefix.length).trim()+" ∧ "+norm(following.result);
    need(norm(raw.result)===norm(expectedRaw),"complete six-group factored raw result");
    need(countOccurrences(raw.result,"backCarry q N 5 = 0")===1&&countOccurrences(raw.result,"backCarry q N 5 = 1")===0,"only stated final-bit equality");
    allContains(raw.result,[
      "nextColumns q N 4 = 9 ∧ q 4 = 9 ∧ backCarry q N 5 = 0",
      "q 2 = 11 ∧ q 3 = 9 ∧ carry q 4 = 1"
    ],"low-nine implication and high-fourth correlation");
    need(map.explicit_rows.length===2&&map.explicit_rows.every(x=>x.rows.length===8)&&manual.word_count_per_tail===8,"retained source word counts");
    return {raw_groups:6,initial_profiles:[[10,0,2],[10,0,11],[10,9,11]],words_per_tail:8,back5:"bounded; fixed0 only for lowq4nine",numeric_inverse_evaluation:0};
  });
  group("canonical t1, short-width exclusions and SAME complete map",()=>{
    allContains(canonical.header,[
      "(hn : 0 < n)","(ht : 1 ≤ t)","(ha : Canonical (orbit n (t - 1)) a N)",
      "(hm : Canonical (orbit n t) m M)","(hM : 5 ≤ M)"
    ],"literal caller");
    allContains(D("output_width").proof,[
      "L = 5 ∨ L = 6 ∨ L = 7 ∨ L = 8 ∨ 9 ≤ L",
      "q 4 = q 0","q 4 = q 1","q 4 = q 2","q 4 = q 3"
    ],"four short symmetry cases");
    allContains(canonical.proof,[
      "have _positiveSeed : 0 < n := hn","rw [one_step_clock t ht]",
      "canonical_next_map n (t - 1) a m N M ha hmNext",
      "output_width (columnSum m M) M hmA hM h0 h1 h2 h3 h4",
      "input_width_eight (columnSum a N) N M hWidth hM9",
      "n_one_one_two_two_high_profile (columnSum a N) N haA hN5 hOutWord",
      "simpa only [nextWidth,hGrow,Nat.one_ne_zero,if_false] using hWidth",
      "refine ⟨hM9,hN8,hGrow,hNM.symm,hWidth,hMap,hQ0,hLow1,hBack5,hInitial,?_⟩",
      "simpa only [hMap 4 (hIndex 4 (by decide))] using hFollowing"
    ],"exact canonical joins");
    allContains(canonical.result,[
      "9 ≤ M ∧ 8 ≤ N ∧ carry (columnSum a N) N = 1 ∧ M = N + 1",
      "(∀ i, i < M → nextColumns (columnSum a N) N i = columnSum m M i)",
      "backCarry (columnSum a N) N 5 ≤ 1",
      "columnSum m M 4 = 9 ∧ (columnSum a N) 4 = 9 ∧ backCarry (columnSum a N) N 5 = 0"
    ],"complete canonical ports");
    need(canonical.proof.indexOf("have hN8")<canonical.proof.indexOf("n_one_one_two_two_high_profile"),"source width before raw application");
    return {canonical_groups:11,age_boundary:1,raw_source_boundary:5,current_width_minimum:9,source_width_minimum:8,width_relation:"M=N+1",same_full_map:true};
  });
  group("whole text construction inverse and unreplayed author history",()=>{
    const inv=JSON.parse(B("inverse"));
    need(JSON.stringify(inv.counts)===JSON.stringify(input.expected.inverse_counts)&&inv.pairs.length===2&&inv.versions.length===4,"inverse schema and counts");
    for(const v of inv.versions)sameIdentity(U,v.body,v.record,"whole inverse version");
    let stages=0;
    for(const p of inv.pairs)for(const s of p.stages){
      stages++;sameIdentity(U,s.before.body,s.before.record,"before "+p.path);sameIdentity(U,s.after.body,s.after.record,"after "+p.path);
      need(s.before.body.slice(s.position,s.position+s.remove.length)===s.remove,"deleted text "+p.path);
      need(s.before.body.slice(0,s.position)+s.insert+s.before.body.slice(s.position+s.remove.length)===s.after.body,"forward text "+p.path);
      need(s.after.body.slice(s.position,s.position+s.insert.length)===s.insert,"inserted text "+p.path);
      need(s.after.body.slice(0,s.position)+s.remove+s.after.body.slice(s.position+s.insert.length)===s.before.body,"reverse text "+p.path);
    }
    need(stages===3&&inv.pairs[0].stages[0].after.body===B("partial"),"partial draft and three stages");
    need(inv.pairs[0].stages[1].after.body===source&&inv.pairs[1].stages[0].after.body===audit,"selected final text");
    const checks=JSON.parse(A("author_checks")),history=JSON.parse(B("history"));
    need(checks.total===8&&checks.passed===8&&checks.failed===0&&checks.source_comparison_invocations===1,"first author8/8");
    need(checks.new_scalar_assignments===722&&checks.new_scalar_invocations===1,"original722 assignments retained");
    need(history.source_corrections_after_first===0,"unchanged first pair history");
    need(JSON.parse(A("donor_peer_review")).selected.source.computed_git_blob===input.roles.donor,"literal donor peer binding");
    return {text_inverse:{pairs:2,stages:3,positions:3,bodies:4},author_history:"8/8 plus722 retained",accepted_or_author_replay:0,source_changes:0};
  });
  const failed=observations.filter(x=>!x.pass).length;
  return {schema:"p196-N1122-high-independent433-checks-v1",status:failed?"FAIL":"PASS",
   total:observations.length,passed:observations.length-failed,failed,observations,
   comparison_invocations:1,manual_topics:manual.topics.length,scalar_assessments:5,
   new_scalar_assignments_executed:0,author_replay:0,ancestor_replay:0,native:0,
   inverse_enumeration:0,rank_propagation:0,source_status:"SOURCE_ONLY_UNCOMPILED"};
}

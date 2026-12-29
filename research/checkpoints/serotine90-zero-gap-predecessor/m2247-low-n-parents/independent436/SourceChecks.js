function compareM2247LowPeer436(inputWrapper,U) {
 const observations=[];
 const norm=s=>s.replace(/\s+/g," ").trim();
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const need=(v,m)=>{if(!v)throw Error(m)};
 const ident=w=>{const r=U.rawIdentity(U.utf8Encode(w.body,33554432));need(r.bytes===w.record.bytes&&r.computed_git_blob===w.record.computed_git_blob&&r.sha256===w.record.sha256,"whole identity "+w.record.computed_git_blob);return r};
 const group=(name,fn)=>{try{const detail=fn();observations.push({name,pass:true,detail})}catch(e){observations.push({name,pass:false,error:String(e.message||e)})}};
 try {
  const I=JSON.parse(inputWrapper.body),A=JSON.parse(I.author_input.body),P=A.pool;
  const get=k=>P[A.roles[k]],body=k=>get(k).body;
  const S=body("source"),T=body("audit"),M=JSON.parse(body("map"));
  const parse=Function(body("parser")+";return parseDH16Declaration;")();
  const auditParse=Function(body("audit_parser")+";return parseZeroSixteenAudits437;")();
  const names=["m_2247_low_n_ports","m_2247_low_n_parents"];
  let D=[],AA=[];
  group("fixed whole source and complete bounded input",()=>{
   ident(inputWrapper);ident(I.author_input);
   for(const w of Object.values(P))ident(w);
   for(const w of Object.values(I.supplements))ident(w);
   need(A.roles.source==="2684428a88ce6f656b5feffe1e293248c9ac46e2","source pin");
   need(A.roles.audit==="09294fa3a9997498479577e316fc8b98047f9dfc","audit pin");
   need(Object.keys(P).length===15,"original direct pool count");
   return {author_direct_bodies:15,supplement_bodies:Object.keys(I.supplements).length,source:get("source").record,audit:get("audit").record};
  });
  group("full raw5 and canonical12 imported statements",()=>{
   D=names.map(n=>parse(S,n));AA=auditParse(T);
   const args=[["q","N","hq","hN","hWord"],["n","t","hn","ht","r","m","N","K","hr","hm","hK","hWord"]];
   need(AA.length===2,"audit example count");
   for(let k=0;k<2;k++){
    need(eq(D[k].args,args[k]),"ordered source arguments "+k);
    need(eq(AA[k].args,args[k]),"ordered audit arguments "+k);
    need(norm(AA[k].header)===norm(D[k].header),"full header "+k);
    need(norm(AA[k].result)===norm(D[k].result),"full result "+k);
    need(norm(AA[k].proof)==="by exact "+names[k]+" "+args[k].join(" "),"full imported application "+k);
    need(norm(M.interfaces[k].header)===norm(D[k].header)&&norm(M.interfaces[k].result)===norm(D[k].result),"operand map "+k);
    need(S.includes("#print axioms "+names[k]),"source query "+k);
    need(T.includes("#print axioms P196.Direct196Nongrowth.M2247LowNParents."+names[k]),"audit query "+k);
   }
   return {raw_arguments:5,canonical_arguments:12,complete_audit_examples:2};
  });
  group("nine exact copied declarations and existing API bindings",()=>{
   need(M.copied_declarations.length===9,"copy count");
   for(const x of M.copied_declarations){
    const donor=P[x.donor.computed_git_blob];need(!!donor,"whole donor "+x.name);
    need(parse(S,x.name).declaration===parse(donor.body,x.name).declaration,"literal donor "+x.name);
    need(parse(S,x.name).declaration===x.declaration,"literal map "+x.name);
   }
   need(body("prefix_provider").includes("import P196.Foundations.LychrelDigitSums"),"canonical Foundation import");
   need(body("prefix_provider").includes(M.provider.even_inverse),"whole existing even inverse");
   const adapt=parse(S,"even_nongrowing_ports").declaration;
   need(adapt.includes("q N i a hq hi hZero hLow hBack hOut"),"all10 even inverse operands");
   need(adapt.includes("N - 1 - i = N - (i + 1)")&&adapt.includes("simpa only [backCarry,hIndex]"),"reflected-index transport");
   need(eq([...S.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]),"single source import");
   need(S.includes("open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization"),"backCarry namespace");
   return {literal_declarations:9,existing_even_inverse_arguments:10,no_donor_proof_execution:true};
  });
  group("eight universal coefficient helpers and actual bounds",()=>{
   const newNames=["scalar_nongrowing_seven","scalar_nongrowing_low_tail","scalar_growing_two_outer","scalar_two_after_eleven","scalar_four_after_zero_nine","scalar_seven_after_four_thirteen","scalar_reflected_windows","scalar_growing_low_tail"];
   const helperNames=[...S.matchAll(/^private theorem (\w+)/gm)].map(x=>x[1]);
   need(helperNames.length===20,"complete private declaration count");
   let max=0;
   for(const name of newNames){
    const h=parse(S,name).header,m=/^\(([^:]+): Nat\)/.exec(h);need(!!m,"first scalar binder "+name);
    const n=m[1].trim().split(/\s+/).length;max=Math.max(max,n);
    need(n<=5,"bounded scalar arity "+name);
    need(h.includes("x ≤ 18")&&h.includes("b ≤ 1"),"coefficient/reflected bit "+name);
    if(name!=="scalar_reflected_windows")need(h.includes("c ≤ 1"),"ordinary bit "+name);
   }
   const tail=norm(parse(S,"scalar_growing_low_tail").header);
   need(tail.includes("10 * b ≤ x + 1")&&tail.includes("x < 10 * (b + 1)"),"both exact reflected windows");
   const growth=norm(parse(S,"growing_2247_ports").proof);
   need(growth.includes("(hq.2.2.1 4 (hIndex 4 (by decide))) (hLowBit 5 (by decide)) (hBit 4) (hLowBit 4 (by decide)) hDiv4 hWindowLow hWindowHigh hEq4"),"actual tail bounds and windows");
   const manual=JSON.parse(I.supplements.manual_review.body);
   need(manual.helper_assessments.length===8&&manual.max_nat_parameters===max,"complete independent scalar assessments");
   return {private_declarations:20,new_coefficient_helpers:8,max_nat_parameters:max,scalar_enumeration:0};
  });
  group("nongrowing four correlated rows and three even inlets",()=>{
   const ng=parse(S,"nongrowing_2247_ports"),r=norm(ng.result);
   need(r.includes("q 0 = 1 ∧ q 1 = 1 ∧ q 2 = 2 ∧ q 3 = 3"),"common nongrowing prefix");
   need(r.includes("carry q 1 = 0 ∧ carry q 2 = 0 ∧ carry q 3 = 0 ∧ carry q 4 = 0"),"ordinary1..4");
   need(r.includes("backCarry q N 1 = 0 ∧ backCarry q N 2 = 0 ∧ backCarry q N 3 = 0 ∧ backCarry q N 4 = 1"),"reflected1..4");
   const rows=[[7,13,1,1],[8,14,1,0],[9,9,0,1],[9,14,1,1]];
   need(eq(M.nongrowing.tail_rows,rows),"four mapped tails");
   for(const [u,x,c,b] of rows)need(r.includes("nextColumns q N 4 = "+u+" ∧ q 4 = "+x+" ∧ carry q 5 = "+c+" ∧ backCarry q N 5 = "+b),"tail "+[u,x,c,b].join(","));
   const proof=norm(ng.proof);
   for(const s of ["q N 0 1 hq (hIndex 0 (by decide)) hZero rfl hBack0 h0","q N 1 1 hq (hIndex 1 (by decide)) hZero hLow1 hBack1 h1","q N 2 2 hq (hIndex 2 (by decide)) hZero hLow2 hBack2 h2"])need(proof.includes(s),"same even inlet "+s);
   return {nongrowing_rows:4,existing_even_inverse_applications:3};
  });
  group("all factored growing profiles and free reflected5",()=>{
   const g=parse(S,"growing_2247_ports"),r=norm(g.result),proof=norm(g.proof);
   const initials=[
    "q 1 = 0 ∧ q 2 = 4 ∧ carry q 2 = 0 ∧ carry q 3 = 0 ∧ backCarry q N 1 = 0 ∧ backCarry q N 2 = 0",
    "q 1 = 0 ∧ q 2 = 13 ∧ carry q 2 = 0 ∧ carry q 3 = 1 ∧ backCarry q N 1 = 0 ∧ backCarry q N 2 = 1",
    "q 1 = 9 ∧ q 2 = 13 ∧ carry q 2 = 1 ∧ carry q 3 = 1 ∧ backCarry q N 1 = 1 ∧ backCarry q N 2 = 1"];
   for(const s of initials)need(r.includes(s),"initial correlated profile");
   for(const s of ["q 3 = 3 ∧ carry q 4 = 0 ∧ backCarry q N 3 = 0","q 3 = 12 ∧ carry q 4 = 1 ∧ backCarry q N 3 = 1","q 4 = nextColumns q N 4 - 3 ∧ carry q 5 = 0 ∧ backCarry q N 4 = 0","q 4 = nextColumns q N 4 + 6 ∧ carry q 5 = 1 ∧ backCarry q N 4 = 1"])need(r.includes(s),"fourth/fifth correlated profile");
   need(r.endsWith("backCarry q N 5 ≤ 1"),"free next reflected carry");
   need(!/backCarry q N 5\s*=/.test(r),"no fixed growing reflected5");
   need(proof.includes("hBack2High.symm.trans hBack2"),"only incompatible high-second/low-third exclusion");
   need(proof.includes("hDiv4 hWindowLow hWindowHigh hEq4"),"both reflected windows used");
   need(M.growing.profiles===36&&M.necessary_only===true,"necessary-only profile count");
   return {initial_phases:3,fourth_phases:2,fifth_phases:2,output_tails:3,necessary_profiles:36,reflected5:"free within bit bound"};
  });
  group("canonical t1 same witnesses full map and mode widths",()=>{
   const can=parse(S,names[1]),proof=norm(can.proof),result=norm(can.result),h=norm(can.header);
   need(h.includes("(ht : 1 ≤ t)")&&h.includes("Canonical (orbit n (t - 1)) r N")&&h.includes("Canonical (orbit n t) m K"),"same supplied clock");
   for(const s of ["rw [one_step_clock t ht]","canonical_next_map n (t - 1) r m N K hr hmNext","previous_width_lower (columnSum r N) N K 5 hK6 hWidth","scalar_width_six K hK hKNotFive","m_2247_low_n_ports (columnSum r N) N hrA hN5 hOutWord","rw [hMap 4 (Nat.lt_of_lt_of_le (by decide : 4 < 5) hK)] at hPorts"])need(proof.includes(s),"canonical binding "+s);
   need(result.startsWith("6 ≤ K ∧ 5 ≤ N ∧ nextWidth (columnSum r N) N = K"),"derived widths");
   need(result.includes("∀ a, a < K → nextColumns (columnSum r N) N a = columnSum m K a"),"complete same map");
   need(result.includes("carry (columnSum r N) N = 0 ∧ N = K")&&result.includes("carry (columnSum r N) N = 1 ∧ N + 1 = K"),"both width modes");
   for(const n of names)need(!/\bomega\b|\bnative_decide\b|\bsorry\b|\badmit\b/.test(parse(S,n).proof),"public solver/placeholder "+n);
   need(!/\b(?:sorry|admit|native_decide)\b|^axiom /m.test(S+"\n"+T),"no unproved/native declaration");
   return {earliest_time:1,current_width_minimum:6,predecessor_width_minimum:5,same_supplied_witnesses:true,whole_map:true};
  });
  group("complete creation inverse and preserved author outcome",()=>{
   const iv=JSON.parse(body("inverse"));
   need(eq(iv.counts,{pairs:2,stages:2,positions:2,whole_bodies:3}),"creation counts");
   const bp=Object.fromEntries(iv.bodies.map(w=>[w.record.computed_git_blob,w]));
   for(const w of iv.bodies)ident(w);
   for(const st of iv.stages){
    const pos=iv.positions.filter(x=>x.stage===st.stage);need(pos.length===1,"one creation span");
    const x=pos[0],before=bp[st.before].body,after=bp[st.after].body;
    need(before.slice(x.offset,x.offset+x.delete_characters)===x.before_text,"exact forward span");
    need(before.slice(0,x.offset)+x.after_text+before.slice(x.offset+x.delete_characters)===after,"forward creation");
    need(after.slice(0,x.offset)+x.before_text+after.slice(x.offset+x.after_text.length)===before,"reverse creation");
   }
   need(iv.pairs[0].after.record.computed_git_blob===A.roles.source&&iv.pairs[1].after.record.computed_git_blob===A.roles.audit,"selected creation outputs");
   const ar=JSON.parse(I.supplements.author_review.body),cc=JSON.parse(I.supplements.author_checker_correction.body);
   need(ar.comparison.total===33&&ar.comparison.passed===33&&ar.comparison.failed===0,"held author33 outcome");
   const failure=JSON.parse(ar.preparation.parse_failure.body);
   need(failure.kind==="SyntaxError"&&failure.comparison_invocations===0,"original parse failure0");
   const b=cc.before.body,a=cc.after.body,x=cc.span;
   need(b.slice(0,x.offset)+x.after+b.slice(x.offset+x.before.length)===a,"sole checker-only correction");
   need(cc.source_or_audit_change===false&&cc.comparison_replay===false,"author qualification");
   need(JSON.parse(I.supplements.manual_review.body).topics.length===17,"complete manual topics");
   return {creation:"2/2/2/3",author_first_completed:"33/33",author_preparation:"SyntaxError; zero observations; exact one-character correction retained",native:0,old_comparison_replay:0};
  });
  const passed=observations.filter(x=>x.pass).length;
  return {schema:"p196-m2247-low-n-independent436-comparison-v1",status:passed===observations.length?"PASS":"FAIL",input:inputWrapper.record,source:get("source").record,audit:get("audit").record,total:observations.length,passed,failed:observations.length-passed,observations,native:0,scalar_enumeration:0,inverse_enumeration:0,rank_propagation:0,ancestor_replay:0,qualification:"One bounded source/API/text comparison after manual review; not Lean compilation or proof execution."};
 } catch(e) {
  return {schema:"p196-m2247-low-n-independent436-comparison-v1",status:"ERROR",input:inputWrapper.record,observations,total:observations.length,passed:observations.filter(x=>x.pass).length,error:String(e.message||e),native:0};
 }
}

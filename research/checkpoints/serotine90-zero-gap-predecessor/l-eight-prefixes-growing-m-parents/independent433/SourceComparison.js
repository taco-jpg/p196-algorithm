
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


function compareL9L14GrowingM433(I,U){
 const author=JSON.parse(I.author_input.body),pool={...author.pool,...I.additional_pool};
 const body=r=>{const x=pool[I.roles[r]];need(x&&typeof x.body==="string","missing role "+r);return x.body;};
 const obj=r=>JSON.parse(body(r));
 const D=Function(body("parser")+";return parseDH16Declaration;")();
 const A=Function(body("audit_parser")+";return parseZeroSixteenAudits437;")();
 const S=body("source"),T=body("audit"),E=I.expected,names=E.public_names,observations=[];
 function group(name,f){try{f();observations.push({name,pass:true});}catch(e){observations.push({name,pass:false,error:String(e?.message||e)});}}
 group("Complete direct input, selected identities and sealed author bindings",()=>{
  sameIdentity(U,I.author_input.body,I.author_input.record,"author input");
  for(const [sha,x] of Object.entries(pool)){need(x.record.computed_git_blob===sha,"pool key identity");sameIdentity(U,x.body,x.record,sha);}
  need(I.whole_direct_body_count===1+Object.keys(pool).length,"whole body count");
  need(I.selected.source.computed_git_blob===I.roles.source&&I.selected.audit.computed_git_blob===I.roles.audit,"selected roles");
  for(const r of ["author_index","author_review"]){const v=obj(r);need(v.selected.source.computed_git_blob===I.roles.source&&v.selected.audit.computed_git_blob===I.roles.audit,r+" selection");}
  need(obj("author_index").input.computed_git_blob===I.author_input.record.computed_git_blob,"author input pin");
 });
 group("Four complete public interfaces, ordered audits and balanced delimiters",()=>{
  const audits=A(T);need(audits.length===4,"four audits");
  for(let i=0;i<names.length;i++){
   const d=D(S,names[i]),a=audits[i];
   need(d.args.length===E.arities[i],"arity "+names[i]);
   need(JSON.stringify(d.args)===JSON.stringify(a.args),"audit args "+names[i]);
   need(norm(d.header)===norm(a.header)&&norm(d.result)===norm(a.result),"full audit type "+names[i]);
   need(norm(a.proof)===norm("by exact "+names[i]+(d.args.length?" "+d.args.join(" "):"")),"ordered call "+names[i]);
   balanced(d.type);balanced(a.header+" : "+a.result);
   need(!/\b(omega|native_decide|sorry|admit)\b/.test(uncomment(d.proof)),"public solver/placeholder "+names[i]);
   need(S.includes("#print axioms "+names[i])&&T.includes("#print axioms "+E.module+"."+names[i]),"axiom queries "+names[i]);
  }
  balanced(S);balanced(T);
  need(!/\b(sorry|admit|native_decide)\b/.test(uncomment(S)),"unproved/native placeholder");
 });
 group("Six literal utility copies and inherited API bindings",()=>{
  need(uncomment(S).split("\n").filter(x=>x.startsWith("import ")).join("\n")==="import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction","single import");
  need(body("prefix_provider").startsWith("import P196.Foundations.LychrelDigitSums"),"canonical Foundation import");
  for(const n of E.donor_names)need(D(S,n).declaration===D(body("donor"),n).declaration,"literal utility "+n);
  allContains(D(S,"growing_balance").declaration,["next_column_overflow_interior q L i hi0 hi ha.2.2.2.1 hGrow","q i + q (i - 1) + carry q i + backCarry q L i","L - i + 1 = L - (i - 1)"],"growing adapter");
  allContains(body("foundation"),["theorem folded_carry_transition (q : Nat → Nat) (L i : Nat)","theorem representation_next (n : Nat) (d q : Nat → Nat) (L : Nat)","theorem next_column_overflow_outer (q : Nat → Nat) (L : Nat)","theorem carry_bounded (q : Nat → Nat) (L : Nat)"],"Foundation APIs");
  allContains(body("prefix_provider"),["theorem canonical_columns_agree (n : Nat) (d e : Nat → Nat) (L W : Nat)","(hd : Canonical n d L) (he : Canonical n e W)"],"canonical agreement");
 });
 group("Universal bounds and actual raw4489 inlet supply",()=>{
  let max=0;const manual=obj("peer_manual");
  need(manual.scalar_assessments.length===13,"thirteen scalar assessments");
  for(const n of E.scalar_names){
   const d=D(S,n),count=[...d.header.matchAll(/\(([^():]+)\s*:\s*Nat\s*\)/g)].reduce((a,m)=>a+m[1].trim().split(/\s+/).length,0);
   need(manual.scalar_assessments.some(x=>x.name===n&&x.nat_values===count),"scalar assessment "+n);
   max=Math.max(max,count);
   if(d.args.includes("x"))need(norm(d.header).includes("(_hx : x ≤ 18)"),"coefficient bound "+n);
  }
  need(max===5&&max===E.maximum_scalar_nat_values,"maximum five Nat values");
  const d=D(S,names[0]);
  need(!d.header.includes("nextColumns q N 4"),"no raw fifth selector");
  allContains(d.header,["(hN : 5 ≤ N)","(hGrow : carry q N = 1)"],"raw boundary/growth");
  allContains(d.proof,["growing_four_four_eight_ports q N hq","(hq.2.2.1 4 (hIndex 4 (by decide)))","(hLowBit 5 (by decide)) (hBit 4) (hLowBit 4 (by decide)) hDiv4 hEq4","rw [hForm3.1,hForm3.2] at hEq4"],"raw inlets");
  allContains(D(S,"scalar_sixteen_after_six_fifteen").header,["(_hx : x ≤ 18)","(hz : z ≤ 1)","(hs : s ≤ 1)","(_hr : b = (x + z) / 10)"],"tail16 bounds");
 });
 group("Three initial phases and twelve/three correlated tail profiles",()=>{
  const d=D(S,names[1]);
  allContains(d.result,[
   "q 1 = 0 ∧ q 2 = 8 ∧ carry q 2 = 0 ∧ carry q 3 = 0 ∧ backCarry q N 1 = 0 ∧ backCarry q N 2 = 0",
   "q 1 = 0 ∧ q 2 = 17 ∧ carry q 2 = 0 ∧ carry q 3 = 1 ∧ backCarry q N 1 = 0 ∧ backCarry q N 2 = 1",
   "q 1 = 9 ∧ q 2 = 17 ∧ carry q 2 = 1 ∧ carry q 3 = 1 ∧ backCarry q N 1 = 1 ∧ backCarry q N 2 = 1",
   "q 3 = 6 ∧ carry q 4 = 0 ∧ backCarry q N 3 = 0",
   "q 3 = 15 ∧ carry q 4 = 1 ∧ backCarry q N 3 = 1",
   "q 4 = 8 ∧ carry q 5 = 0 ∧ backCarry q N 4 = 0",
   "q 4 = 17 ∧ carry q 5 = 1 ∧ backCarry q N 4 = 1",
   "backCarry q N 5 ≤ 1",
   "nextColumns q N 4 = 16 ∧ q 3 = 6 ∧ q 4 = 9 ∧ carry q 4 = 0 ∧ carry q 5 = 0 ∧ backCarry q N 3 = 0 ∧ backCarry q N 4 = 1 ∧ backCarry q N 5 = 1"
  ],"correlated ports");
  allContains(d.proof,["growing_l_4489_fifth_le_eleven q N hq hN hGrow","scalar_fourteen_after_six_fifteen","scalar_sixteen_after_six_fifteen","scalar_high_after_six_fifteen","Or.inl ⟨h4,hPhase3,hPhase4,hBit 5⟩"],"classification assembly");
  need(E.factorized_profiles.tail14===3*2*2&&E.factorized_profiles.tail16===3,"factored count; no enumeration");
 });
 group("SAME canonical ancestry, t1, derived room and returned growth",()=>{
  const d=D(S,names[2]);
  need(JSON.stringify(d.args)===JSON.stringify(["n","t","hn","ht","m","l","Q","K","hm","hl","hK","hWord"]),"twelve operands");
  allContains(d.header,["(ht : 1 ≤ t)","(hm : Canonical (orbit n (t - 1)) m Q)","(hl : Canonical (orbit n t) l K)","(hK : 5 ≤ K)"],"supplied frame");
  need(!d.header.includes("carry (columnSum m Q) Q = 1"),"no caller growth");
  allContains(d.result,["6 ≤ K ∧ 5 ≤ Q ∧ nextWidth (columnSum m Q) Q = K","(∀ a, a < K → nextColumns (columnSum m Q) Q a = columnSum l K a)","(carry (columnSum m Q) Q = 1 → Q + 1 = K"],"returned facts");
  allContains(d.proof,["have _positiveSeed : 0 < n := hn","have hTailLower : 14 ≤ columnSum l K 4","have hKNotFive : K ≠ 5","hlA.2.2.2.1 0 hlA.1","rw [one_step_clock t ht]","canonical_next_map n (t - 1) m l Q K hm hlNext","previous_width_lower (columnSum m Q) Q K 5 hK6 hWidth","refine ⟨hK6,hQ5,hWidth,hMap,?_⟩","intro hGrow","l_eight_growing_m_ports (columnSum m Q) Q hmA hQ5 hGrow hOutWord","exact ⟨hQK,hPorts⟩"],"canonical assembly");
 });
 group("Fixed zero-second regression and source-only execution boundary",()=>{
  const d=D(S,names[3]),a=A(T)[3];
  allContains(d.result,["| 0 => 13 | 1 => 0 | 2 => 8 | 3 => 6 | 4 => 8","| 5 => 8 | 6 => 6 | 7 => 8 | 8 => 0 | 9 => 13 | _ => 0","Admissible 10 q ∧ carry q 10 = 1 ∧ q 1 = 0","nextColumns q 10 3 = 14 ∧ nextColumns q 10 4 = 14"],"regression assertion");
  allContains(d.proof,["regression_index_cases i hi","regression_no_center i hCenter"],"regression proof structure");
  need(norm(d.result)===norm(a.result),"full0 audit");
  need(I.operations.regression_evaluation===0&&I.operations.native===0,"execution limits");
 });
 group("Complete creation/layout inverse in both textual directions",()=>{
  const inv=obj("inverse"),B=new Map(inv.bodies.map(x=>[x.record.computed_git_blob,x.body]));
  for(const k of ["pairs","stages","positions","whole_bodies"])need(inv.counts[k]===E.inverse_counts[k],"inverse count "+k);
  need(inv.pairs.length===2&&inv.stages.length===4&&inv.positions.length===5&&inv.bodies.length===5,"inverse arrays");
  for(const x of inv.bodies)sameIdentity(U,x.body,x.record,"inverse body");
  for(const st of inv.stages){
   const before=B.get(st.before),after=B.get(st.after);need(typeof before==="string"&&typeof after==="string","stage bodies");
   const ps=inv.positions.filter(x=>x.stage===st.stage).sort((a,b)=>a.offset-b.offset);
   let cursor=0,forward="",delta=0,adjusted=[];
   for(const p of ps){
    need(p.pair===st.pair&&p.delete_characters===p.before_text.length,"span metadata");
    need(p.offset>=cursor&&before.slice(p.offset,p.offset+p.before_text.length)===p.before_text,"exact deletion");
    forward+=before.slice(cursor,p.offset)+p.after_text;adjusted.push({...p,out_offset:p.offset+delta});
    cursor=p.offset+p.before_text.length;delta+=p.after_text.length-p.before_text.length;
   }
   forward+=before.slice(cursor);need(forward===after,"forward stage "+st.stage);
   cursor=0;let reverse="";
   for(const p of adjusted){need(after.slice(p.out_offset,p.out_offset+p.after_text.length)===p.after_text,"inverse deletion");reverse+=after.slice(cursor,p.out_offset)+p.before_text;cursor=p.out_offset+p.after_text.length;}
   reverse+=after.slice(cursor);need(reverse===before,"reverse stage "+st.stage);
  }
  need(inv.pairs[0].after.record.computed_git_blob===I.roles.source&&inv.pairs[1].after.record.computed_git_blob===I.roles.audit,"selected inverse finals");
  need(obj("refinement").spans.reduce((n,x)=>n+x.occurrences,0)===3,"three layout occurrences");
  need(norm(body("initial_source"))===norm(S)&&norm(body("initial_audit"))===norm(T),"layout-only token preservation");
 });
 group("Original first records, author35 history and wording-only correction",()=>{
  const a=obj("first"),b=obj("selected_first"),r=obj("author_checks"),v=obj("author_review"),it=obj("author_intent"),w=obj("author_wording");
  need(a.selected.source.record.computed_git_blob===I.roles.initial_source&&a.selected.audit.record.computed_git_blob===I.roles.initial_audit,"original First pair");
  need(b.selected.source.record.computed_git_blob===I.roles.source&&b.selected.audit.record.computed_git_blob===I.roles.audit,"selected First pair");
  need(r.total===35&&r.passed===35&&r.failed===0,"saved author result");
  need(it.comparison_number===1&&it.prior_invocations===0,"saved author intent");
  need(v.method.new_bounded_comparisons===1&&v.method.first_pass_observations===35,"saved author method");
  sameIdentity(U,w.before.body,w.before.record,"old review");sameIdentity(U,w.after.body,w.after.record,"current review");
  need(w.after.body===body("author_review"),"wording final body");
  need(w.selected_source_and_audit_unchanged===true&&w.all35_observations_unchanged===true&&w.whole_checker_replayed===false,"wording limits");
  need(I.operations.author_replay===0&&I.operations.ancestor_replay===0&&I.operations.inverse_enumeration===0&&I.operations.rank_propagation===0,"no old replay");
 });
 return{schema:"p196-l-eight-growing-m-independent433-checks-v1",selected:I.selected,observations,total:observations.length,passed:observations.filter(x=>x.pass).length,failed:observations.filter(x=>!x.pass).length,status:observations.every(x=>x.pass)?"PASS_SOURCE_API":"REVIEWER_OR_SOURCE_FAILURE_REQUIRES_CLASSIFICATION",comparison_invocations:1,author_replay:0,ancestor_replay:0,native:0,inverse_enumeration:0,rank_propagation:0,regression_evaluation:0,qualification:"Static source/API/custody observations. No Lean proof, regression/model or old checker is executed."};
}

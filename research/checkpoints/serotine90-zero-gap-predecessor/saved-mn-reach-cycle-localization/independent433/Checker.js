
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


function compareSavedMNCycleAge433(P,U){
 const observations=[];
 const get=r=>{const w=P.pool[P.roles[r]];need(w&&typeof w.body==="string","missing complete role "+r);return w.body;};
 const record=r=>P.pool[P.roles[r]].record;
 const eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
 const group=(name,f)=>{try{const details=f();observations.push({name,status:"PASS",details});}catch(e){observations.push({name,status:"FAIL",error:String(e.message||e)});}};
 const D=Function(get("parser")+";return parseDH16Declaration;")();
 const A=Function(get("audit_parser")+";return parseZeroSixteenAudits437;")();
 const s=get("source"),a=get("audit");
 const names=["saved_cycle_root_age_le_nineteen","numeric_no_saved_cycle_closer_at_twenty_four"];
 const ds=names.map(n=>D(s,n));
 group("Whole selected custody and complete two-file creation inverse",()=>{
   for(const [sha,w]of Object.entries(P.pool)){sameIdentity(U,w.body,w.record,sha);need(w.record.computed_git_blob===sha,"pool key");}
   sameIdentity(U,P.author_input.body,P.author_input.record,"author input");
   need(Object.keys(P.pool).length===P.direct_bodies&&P.author_input_containers===1&&P.total_body_containers===P.direct_bodies+1,"explicit direct/container counts");
   const first=JSON.parse(get("first"));need(first.source.body===s&&first.audit.body===a,"immutable first pair");
   const inv=JSON.parse(get("inverse"));
   need(eq(inv.counts,{pairs:2,stages:2,positions:2,whole_bodies:3}),"creation counts");
   const bodyMap=new Map(inv.bodies.map(w=>[w.record.computed_git_blob,w.body]));
   for(const wof of inv.bodies)sameIdentity(U,wof.body,wof.record,"creation body");
   for(let i=0;i<2;i++){
     const pair=inv.pairs[i],stage=inv.stages[i],pos=inv.positions[i],wanted=i?a:s;
     const before=bodyMap.get(stage.before),after=bodyMap.get(stage.after);
     need(before===""&&after===wanted&&pair.before.exists===false&&pair.after.exists===true,"creation existence/body");
     need(pair.after.record.computed_git_blob===stage.after&&pos.offset===0&&pos.delete_characters===0&&pos.before_text===""&&pos.after_text===wanted,"exact creation position");
     need(before.slice(0,pos.offset)+pos.after_text+before.slice(pos.offset+pos.delete_characters)===after,"creation forward");
     need(after.slice(0,pos.offset)+pos.before_text+after.slice(pos.offset+pos.after_text.length)===before,"creation reverse");
   }
   return {direct_bodies:P.direct_bodies,author_input_containers:1,creation:[2,2,2,3]};
 });
 group("Full8/full9 audits and literal nine-argument provider application",()=>{
   const expected=[["n","t","hn","d","L","hd","hL","hPrefix"],["n","t","hn","ht","d","L","hd","hL","hPrefix"]];
   const audits=A(a);need(audits.length===2,"two complete examples");
   const map=JSON.parse(get("map"));
   for(let i=0;i<2;i++){
     need(eq(ds[i].args,expected[i])&&eq(audits[i].args,expected[i]),"complete ordered arguments "+i);
     need(norm(ds[i].header)===norm(audits[i].header)&&norm(ds[i].result)===norm(audits[i].result),"complete audit type "+i);
     need(norm(audits[i].proof)===norm("by exact "+names[i]+" "+expected[i].join(" ")),"exact audit application "+i);
     need(a.includes("#print axioms "+P.module+"."+names[i]),"full axiom query "+i);
     need(norm(map.endpoints[i].full_header)===norm(ds[i].header)&&eq(map.endpoints[i].args,expected[i]),"frozen map "+i);
   }
   const provider=D(get("closing_source"),"numeric_no_prefix_ten_fifteen_five_zero");
   need(eq(provider.args,expected[1])&&norm(provider.result)==="False"&&norm(provider.header).includes("(ht : 4 ≤ t)"),"provider full9 age inlet");
   allContains(provider.header,["(hn : 0 < n)","(hd : Canonical (orbit n t) d L)","(hL : 4 ≤ L)","columnSum d L 0 = 10 ∧ columnSum d L 1 = 15 ∧ columnSum d L 2 = 5 ∧ columnSum d L 3 = 0"],"literal provider operands");
   allContains(ds[0].proof,["by_cases ht : 20 ≤ t","FourColumnForcedGrowthAndClosing.numeric_no_prefix_ten_fifteen_five_zero n (t - 16) hn (closing_age t ht) d L hd hL hPrefix","exact small_root_age t ht"],"first composition");
   need(norm(ds[0].result)==="t ≤ 19"&&norm(ds[1].result)==="False","public conclusions");
   return {interfaces:[8,9],provider_arguments:9,canonical_witness:"same supplied d,L"};
 });
 group("Four exact clock statements and SAME natural-subtraction transport",()=>{
   const specs=[
    ["closing_age","(t : Nat) (ht : 20 ≤ t)","4 ≤ t - 16"],
    ["small_root_age","(t : Nat) (ht : ¬ 20 ≤ t)","t ≤ 19"],
    ["closing_clock","(t : Nat)","(t - 8) - 16 = t - 24"],
    ["late_root_age_false","(t : Nat) (ht : 28 ≤ t) (hAge : t - 8 ≤ 19)","False"]
   ];
   for(const [n,h,r]of specs){const d=D(s,n);need(norm(d.header)===norm(h)&&norm(d.result)===norm(r)&&norm(d.proof)==="by omega","clock declaration "+n);}
   need([...s.matchAll(/^private theorem /gm)].length===4,"exact private clock set");
   allContains(ds[1].proof,["have hdShift : Canonical (orbit n ((t - 8) - 16)) d L := by rw [closing_clock t] exact hd","have hAge := saved_cycle_root_age_le_nineteen n (t - 8) hn d L hdShift hL hPrefix","exact late_root_age_false t ht hAge"],"SAME shifted proof");
   need(ds.every(d=>!/\bomega\b/.test(uncomment(d.proof))),"public solver zero");
   need(s.split("\n").filter(x=>x.startsWith("import ")).join("\n")==="import P196.Direct196Nongrowth.FourColumnForcedGrowthAndClosing","sole inherited import");
   balanced(s);balanced(a);need(!/\b(sorry|admit|native_decide)\b/.test(uncomment(s)),"source proof boundary");
   const m=JSON.parse(get("peer_manual"));need(m.helper_assessments.length===4&&m.helper_assessments.every(x=>x.Nat_values===1),"four manual one-Nat assessments");
   return {clock_helpers:4,max_Nat_values:1,boundaries:["T=20 -> closing age4","t=28 -> closing age4"],public_solver_calls:0};
 });
 group("Literal saved-direction data without graph or rank execution",()=>{
   const report=JSON.parse(get("report")),paths=JSON.parse(get("paths")),data=JSON.parse(get("cycle_data")),seven=JSON.parse(get("seven_projection"));
   need(get("driver").includes(report.direction.exact_driver_assignment)&&report.direction.exact_driver_assignment.includes("reach[z]={parent:k,word:q}"),"literal discovery-parent assignment");
   need(eq(paths.cycles[0].cycle,data.cycle)&&eq(report.cycle.exact_nodes,data.cycle),"same saved cycle data");
   need(data.cycle.length===18&&eq(data.cycle[0],data.cycle[17])&&eq(data.cycle[16],[10,15,5,0,0]),"saved closing position16");
   need(paths.traces.length===7&&report.traces.length===7&&seven.queries.length===7,"seven saved queries");
   const cycleSet=new Set(data.cycle.map(w=>w.join(",")));
   let entries=0;
   for(let i=0;i<7;i++){
     const p=paths.traces[i],r=report.traces[i],q=seven.queries[i],row=report.immediate_rows[i];
     need(eq(p.word,r.word)&&eq(q.word,r.word)&&eq(row.word,r.word),"same query order");
     need(eq([...p.records].reverse().map(z=>z.saved.word),r.recorded_path),"reported path is reversed saved pointer sequence");
     for(let j=0;j<p.records.length;j++){const z=p.records[j];need(z.key===z.saved.word.join(","),"saved key");need(z.saved.parent===(j+1<p.records.length?p.records[j+1].key:null),"literal pointer join");}
     const c=r.common_cycle_prefix_nodes;
     need(r.recorded_path.slice(0,c).every((w,j)=>eq(w,data.cycle[j]))&&eq(r.divergence_from,r.recorded_path[c-1])&&eq(r.branch_child,r.recorded_path[c])&&eq(r.cycle_child,data.cycle[c]),"recorded divergence");
     need(!cycleSet.has(r.word.join(","))&&r.recorded_path.slice(c).every(w=>!cycleSet.has(w.join(","))),"saved query/post-divergence outside this cycle");
     need(eq(row.nongrowing_predecessors,q.row.nonOverflow)&&eq(row.growing_predecessors,q.row.overflow)&&row.stored_row===q.row.r,"literal saved immediate row");
     need(q.saved_rank===null&&row.saved_rank===null,"null saved rank retained");
     for(const w of q.row.predecessors){entries++;need(!cycleSet.has(w.join(",")),"saved immediate entry outside cycle");}
   }
   need(entries===58,"58 saved immediate entries");
   need(report.bounded_findings.includes("No finite rank for any of the seven words follows from this projection."),"no finite rank inference");
   need(report.cycle.remaining_obligation.includes("No such return witness is present"),"actual return witness absent");
   return {saved_queries:7,saved_immediate_entries:58,cycle_edges:17,driver_executions:0,inverse_enumerations:0,rank_propagations:0};
 });
 group("Qualified author history and unaccepted direct dependency preserved",()=>{
   const review=JSON.parse(get("author_review")),checks=JSON.parse(get("author_checks")),failure=JSON.parse(get("author_parse_failure")),correction=JSON.parse(get("author_parse_correction"));
   need(checks.status==="PASS"&&checks.total===21&&checks.passed===21&&checks.invocation===1,"held author executable result");
   need(failure.status==="FUNCTION_CONSTRUCTION_SYNTAX_ERROR_BEFORE_INVOCATION"&&failure.executed_observations===0&&failure.comparison_invocations===0,"held zero-observation parse failure");
   need(correction.spans.length===14&&correction.executed_observations_before_repair===0&&correction.prior_comparison_invocations===0&&correction.source_audit_unchanged===true,"literal narrow author correction history");
   need(correction.new_checker.body===get("author_checker")&&correction.failure.body===get("author_parse_failure"),"full corrected checker/failure custody");
   need(review.dependency.source.computed_git_blob===P.roles.closing_source&&review.dependency.audit.computed_git_blob===P.roles.closing_audit,"exact inherited source/audit");
   need(review.dependency.status.includes("SOURCE_CLOSED_ONLY")&&P.dependency_status.includes("not held"),"no inferred native acceptance");
   need(Object.values(P.no_replay).every(x=>x===0),"operation boundaries");
   return {author_history:"zero-observation syntax error then21/21; no replay",dependency_status:"SOURCE_CLOSED_ONLY_NATIVE_RECEIPT_NOT_HELD",original_seven_cases:"not closed"};
 });
 return {schema:"p196-independent433-saved-MN-cycle-age-checks-v1",observations,total:observations.length,passed:observations.filter(x=>x.status==="PASS").length,failed:observations.filter(x=>x.status==="FAIL"),driver:0,solver_port:0,graph_build:0,inverse_enumeration:0,rank_propagation:0,Lean:0,native:0,author_replay:0,ancestor_replay:0};
}

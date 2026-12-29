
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


/* New integration checks only; accepted supplier proofs and native receipts are not executed. */
function compareKNineL433(input,U){
  const observations=[];
  const group=(name,fn)=>{try{observations.push({name,pass:true,detail:fn()});}
    catch(e){observations.push({name,pass:false,error:String(e.message||e)});}};
  const author=JSON.parse(input.author_input.body);
  const direct=Object.fromEntries(author.bodies.map(x=>[x.key,x]));
  const B=role=>{const x=direct[input.roles[role]];need(x&&typeof x.body==="string","missing role "+role);return x.body;};
  const A=role=>{const x=input.additional_bodies[role];need(x&&typeof x.body==="string","missing additional body "+role);return x.body;};
  const parse=Function(A("declaration_parser")+";return parseDH16Declaration;")();
  const parseAudits=Function(A("audit_parser")+";return parseZeroSixteenAudits437;")();
  const source=B("source"),audit=B("audit");
  const current=parse(source,input.expected.name);
  const donor=parse(B("donor"),input.expected.donor_name);
  const obstruction=parse(B("obstruction"),input.expected.obstruction_name);
  const first=JSON.parse(B("first")),manual=JSON.parse(A("peer_manual"));
  group("whole direct input, immutable first construction and selected pair",()=>{
    sameIdentity(U,input.author_input.body,input.author_input.record,"whole author input");
    need(author.bodies.length===10&&Object.keys(direct).length===10,"ten distinct author bodies");
    for(const x of author.bodies)sameIdentity(U,x.body,x.record,x.key);
    for(const [key,x] of Object.entries(input.additional_bodies))sameIdentity(U,x.body,x.record,key);
    need(Object.keys(input.additional_bodies).length===7,"seven additional direct bodies");
    need(input.counts.direct_bodies===17&&input.counts.author_input_containers===1&&input.counts.total_whole_bodies===18,"explicit direct/container totals");
    need(first.source.computed_git_blob===input.selected.source.computed_git_blob&&first.audit.computed_git_blob===input.selected.audit.computed_git_blob,"first selected identity");
    need(direct[input.roles.source].record.computed_git_blob===input.selected.source.computed_git_blob&&direct[input.roles.audit].record.computed_git_blob===input.selected.audit.computed_git_blob,"selected whole body binding");
    need(norm(first.construction.header)===norm(current.header)&&norm(first.construction.result)===norm(current.result)&&norm(first.construction.proof)===norm(current.proof),"complete immutable first declaration");
    return {direct_bodies:17,author_input_containers:1,total_whole_bodies:18,source_changed:false,audit_changed:false};
  });
  group("full15 caller, complete audit and exact imported modules",()=>{
    const examples=parseAudits(audit);need(examples.length===1,"one complete imported audit");
    need(JSON.stringify(current.args)===JSON.stringify(input.expected.args),"ordered full15 caller");
    need(norm(current.header)===norm(examples[0].header)&&norm(current.result)===norm(examples[0].result),"complete imported type");
    need(norm(examples[0].proof)===input.expected.module+"."+input.expected.name+" "+input.expected.args.join(" "),"all15 audit operands");
    need(audit.includes("#print axioms "+input.expected.module+"."+input.expected.name),"complete axioms query");
    const imports=[...source.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]);
    need(JSON.stringify(imports)===JSON.stringify([
      "P196.Direct196Nongrowth.KSixPrefixesNongrowingLParents",
      "P196.Direct196Nongrowth.LFourFourEightNineEighteenObstruction"
    ]),"exact two imports");
    balanced(source);balanced(audit);
    need(!/\b(sorry|admit|native_decide|unsafe)\b/.test(uncomment(source+"\n"+audit)),"no proof holes/native tactic");
    need(!/^\s*axiom\b/m.test(uncomment(source)),"no new axioms");
    return {arity:15,complete_audit:true,delimiters:true,imports};
  });
  group("SAME full12 applications and exact t2 ancestry boundary",()=>{
    need(donor.args.length===12&&obstruction.args.length===12,"two full12 interfaces");
    need(JSON.stringify(donor.args)===JSON.stringify(["n","t","hn","ht","l","k","Q","K","hl","hk","hK","hWord"]),"donor operand order");
    need(JSON.stringify(obstruction.args)===JSON.stringify(["n","t","hn","ht","m","l","M","L","hm","hl","hL","hWord"]),"obstruction operand order");
    need(norm(obstruction.result)==="False","obstruction conclusion");
    allContains(current.header,[
      "(ht : 2 ≤ t)","(hm : Canonical (orbit n (t - 2)) m M)",
      "(hl : Canonical (orbit n (t - 1)) l Q)","(hk : Canonical (orbit n t) k K)","(hK : 5 ≤ K)"
    ],"supplied witnesses and boundary");
    allContains(current.proof,[
      "have ht1 : 1 ≤ t := by omega",
      "have htL : 1 ≤ t - 1 := by omega",
      "have hClock : (t - 1) - 1 = t - 2 := by omega",
      "have hmPrev : Canonical (orbit n ((t - 1) - 1)) m M := by rw [hClock] exact hm",
      "k_six_prefixes_nongrowing_l_parents n t hn ht1 l k Q K hl hk hK hWord",
      "numeric_no_l_448918 n (t - 1) hn htL m l M Q hmPrev hl hQ ⟨h0,h1,h2,hPair.1,hPair.2⟩"
    ],"exact applications");
    need(countOccurrences(current.proof,input.expected.donor_name)===1&&countOccurrences(current.proof,input.expected.obstruction_name)===1,"one ordered call per supplier");
    need((uncomment(current.proof).match(/\bomega\b/g)||[]).length===3,"only three clock implications");
    return {supplier_arities:[12,12],same_witnesses:["m/M at t-2","l/Q at t-1","k/K at t"],boundary:2,new_coefficient_helpers:0,new_clock_implications:3};
  });
  group("single literal case removal with all other correlations retained",()=>{
    const removed=input.expected.removed_case;
    need(countOccurrences(donor.result,removed)===1,"unique removed donor row");
    need(first.construction.removed_case===removed,"original construction delta");
    need(norm(donor.result.replace(removed,""))===norm(current.result),"whole result equals donor minus exactly one row");
    allContains(current.proof,[
      "refine ⟨hQ,hZero,hEq,hWidth,hMap,h0,h1,h2,hLow1,hLow2,hLow3, hBack1,hBack2,hBack3,?_⟩",
      "rcases hTail with h10 | h15 | h13 | h17",
      "exact Or.inl h10","exact Or.inr (Or.inl h15)","exact Or.inr (Or.inr h13)",
      "False.elim (hExclude ⟨hL3,h17.2.1⟩)",
      "exact Or.inl ⟨hK3,Or.inr hHigh⟩","exact Or.inr hSeventeen"
    ],"retained logical branches");
    need(manual.retained_rows.length===9,"nine manual source rows");
    need(manual.retained_rows.some(x=>x.L3===14&&x.L4===18&&x.back5===0),"L3fourteen/L4eighteen not removed");
    return {removed:{K3:9,K4:17,L3:9,L4:18,back5:1},retained_cases:9,common_fields:14,complete_map_retained:true};
  });
  group("accepted dependency bindings and unmodified author history",()=>{
    const bindings=[
      ["donor_native","donor","donor_audit","P196.Direct196Nongrowth.KSixPrefixesNongrowingLParents"],
      ["obstruction_native","obstruction","obstruction_audit","P196.Direct196Nongrowth.LFourFourEightNineEighteenObstruction"]
    ];
    const receipts=[];
    for(const [nr,sr,ar,module] of bindings){
      const r=JSON.parse(B(nr));
      need(r.status==="THREEPASS_EXACT_SELECTED_TARGET"&&r.module===module,"exact native provider status "+module);
      need(r.selected.source.git_blob===direct[input.roles[sr]].record.computed_git_blob&&r.selected.audit.git_blob===direct[input.roles[ar]].record.computed_git_blob,"native selected body binding "+module);
      need(r.stages.length===3&&r.stages.every(x=>x.status==="PASS"&&x.exit_code===0)&&r.selected_and_dependency_unchanged===true,"recorded provider stages "+module);
      receipts.push({module,result:direct[input.roles[nr]].record.computed_git_blob,stages:"3 PASS",replayed:false});
    }
    const pre=JSON.parse(A("author_preflight")),review=JSON.parse(A("author_review")),index=JSON.parse(A("author_index"));
    need(pre.status==="PASS"&&pre.observations.length===3&&pre.observations.every(x=>x.pass),"recorded preliminary source preflight");
    need(author.first_comparison_count===0,"author frozen-input chronology retained");
    need(review.source_edits_after_first===0&&review.new_coefficient_helpers===0,"unchanged author source");
    need(index.selected.source.computed_git_blob===input.selected.source.computed_git_blob&&index.selected.audit.computed_git_blob===input.selected.audit.computed_git_blob,"final author selected pair");
    need(input.history.reviewer_preparation.length===1&&input.history.reviewer_preparation[0].comparison_invocations===0,"aborted-before-dispatch preparation history");
    return {dependency_receipts:receipts,author_preflight_observations:3,author_frozen_full_comparison_claimed:false,current_wrapper_native:"PENDING",source_corrections:0};
  });
  const failed=observations.filter(x=>!x.pass).length;
  return {schema:"p196-K-six-nine-L-independent433-checks-v1",status:failed?"FAIL":"PASS",
   total:observations.length,passed:observations.length-failed,failed,observations,
   independent_comparison_invocations:1,manual_topics:manual.topics.length,
   author_preflight_replay:0,ancestor_replay:0,new_coefficient_enumeration:0,native:0,
   inverse_enumeration:0,rank_propagation:0,source_status:"SOURCE_ONLY_NATIVE_PENDING"};
}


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


function compareL448918433(I,U){
 const author=JSON.parse(I.author_input.body),pool={...author.pool,...I.additional_pool},obs=[];
 const body=r=>{const x=pool[I.roles[r]];need(x&&typeof x.body==="string","missing role "+r);return x.body;};
 const obj=r=>JSON.parse(body(r));
 const D=Function(body("parser")+";return parseDH16Declaration;")(),A=Function(body("audit_parser")+";return parseZeroSixteenAudits437;")();
 const S=body("source"),T=body("audit"),NG=body("nongrowing_supplier"),G=body("growing_supplier");
 function group(name,f){try{f();obs.push({name,pass:true});}catch(e){obs.push({name,pass:false,error:String(e?.message||e)});}}
 group("Complete whole-body custody and unchanged first pair",()=>{
  sameIdentity(U,I.author_input.body,I.author_input.record,"author input");
  for(const [sha,x] of Object.entries(pool)){need(x.record.computed_git_blob===sha,"pool key");sameIdentity(U,x.body,x.record,sha);}
  need(I.whole_direct_body_count===1+Object.keys(pool).length,"direct body count");
  const first=obj("first");need(first.source.body===S&&first.audit.body===T,"FirstComplete literal source/audit");
  need(I.selected.source.computed_git_blob===I.roles.source&&I.selected.audit.computed_git_blob===I.roles.audit,"selected identities");
  need(obj("author_index").selected.source.computed_git_blob===I.roles.source&&obj("author_index").selected.audit.computed_git_blob===I.roles.audit,"author index selection");
 });
 group("Exact full5/full12 False types and imported audits",()=>{
  const audits=A(T);need(audits.length===2,"two audits");
  for(let i=0;i<2;i++){
   const n=I.expected.public_names[i],d=D(S,n),a=audits[i];
   need(d.args.length===I.expected.arities[i],"arity "+n);
   need(d.result==="False"&&a.result==="False","complete False conclusion "+n);
   need(norm(d.header)===norm(a.header)&&JSON.stringify(d.args)===JSON.stringify(a.args),"complete audit header "+n);
   need(norm(a.proof)===norm(n+" "+d.args.join(" ")),"ordered imported call "+n);
   need(S.includes("#print axioms "+n)&&T.includes("#print axioms "+n),"axiom queries "+n);
   need(!/\b(omega|native_decide|sorry|admit)\b/.test(uncomment(d.proof)),"public solver/placeholder "+n);
  }
  balanced(S);balanced(T);need(!/\b(sorry|admit|native_decide)\b/.test(uncomment(S)),"unproved/native placeholder");
 });
 group("Terminal0/1 split uses actual carry bound and literal bit adapter",()=>{
  need(D(S,"bit_one").declaration===D(NG,"bit_one").declaration,"literal inherited bit_one");
  const r=D(S,"no_l_448918");
  need(JSON.stringify(r.args)===JSON.stringify(["q","N","hq","hN","hWord"]),"raw5 operands");
  need(!r.header.includes("(hGrow")&&!r.header.includes("(hZero"),"phase-free caller");
  allContains(r.proof,["by_cases hZero : carry q N = 0","bit_one (carry q N)","(carry_bounded q N hq.2.2.1 N (Nat.le_refl N)) hZero"],"physical terminal split");
  allContains(body("foundation"),["theorem carry_bounded (q : Nat → Nat) (L : Nat)","(hq : ∀ i, i < L → q i ≤ 18)","∀ i, i ≤ L → carry q i ≤ 1"],"carry bound API");
 });
 group("Both exact supplier applications and closed tail18 contradiction",()=>{
  const r=D(S,"no_l_448918"),z=D(NG,"no_nongrowing_l_448918"),g=D(G,"growing_l_4489_fifth_le_eleven");
  need(JSON.stringify(z.args)===JSON.stringify(["q","N","hq","hN","hZero","h0","h1","h2","h3","h4"]),"nongrowing full10");
  need(JSON.stringify(g.args)===JSON.stringify(["q","N","hq","hN","hGrow","hWord"]),"growing raw6");
  allContains(z.header,["(hq : Admissible N q)","(hN : 5 ≤ N)","(hZero : carry q N = 0)","(h4 : nextColumns q N 4 = 18)"],"nongrowing domains");
  allContains(g.header,["(hq : Admissible N q)","(hN : 5 ≤ N)","(hGrow : carry q N = 1)"],"growing domains");
  need(norm(g.result)==="nextColumns q N 4 ≤ 11","growing upper bound");
  allContains(r.proof,[
   "P196.Direct196Nongrowth.LFourFourEightNineEighteenGrowing.no_nongrowing_l_448918 q N hq hN hZero h0 h1 h2 h3 h4",
   "P196.Direct196Nongrowth.LEightPrefixesGrowingMParents.growing_l_4489_fifth_le_eleven q N hq hN hGrow ⟨h0,h1,h2,h3⟩",
   "have hImpossible : 18 ≤ 11 := by simpa only [h4] using hBound",
   "exact (by decide : ¬ (18 ≤ 11)) hImpossible"
  ],"ordered phase branches");
 });
 group("SAME canonical full12, internally derived predecessor width and five bounded transports",()=>{
  const d=D(S,"numeric_no_l_448918"),p=D(NG,"l_448918_forces_growing_predecessor");
  need(norm(d.header)===norm(p.header),"unchanged full canonical header");
  need(JSON.stringify(d.args)===JSON.stringify(["n","t","hn","ht","m","l","M","L","hm","hl","hL","hWord"]),"canonical ordered operands");
  allContains(p.result,["9 ≤ L ∧ 8 ≤ M","∀ i, i < L → nextColumns (columnSum m M) M i = columnSum l L i"],"supplier exact domains/map");
  allContains(d.proof,[
   "obtain ⟨_hL9,hM8,_hGrow,_hRelation,_hWidth,hMap,_hHead,_hLow,_hBack⟩ :=",
   "P196.Direct196Nongrowth.LFourFourEightNineEighteenGrowing.l_448918_forces_growing_predecessor n t hn ht m l M L hm hl hL hWord",
   "have hM5 : 5 ≤ M := Nat.le_trans (by decide : 5 ≤ 8) hM8",
   "NormalizationBridge.canonical_admissible (orbit n (t - 1)) m M hm",
   "have hIndex (i : Nat) (hi : i < 5) : i < L := Nat.lt_of_lt_of_le hi hL",
   "exact no_l_448918 (columnSum m M) M hmA hM5 hOut"
  ],"canonical composition");
  for(let i=0;i<5;i++)need(d.proof.includes("hMap "+i+" (hIndex "+i+" (by decide))"),"bounded coefficient map "+i);
  need(!/\b(Exists\.choose|canonical_exists)\b/.test(d.proof),"no witness reselection");
 });
 group("Exact dependency status, reused growing peer and preserved author11 receipt",()=>{
  const native=obj("nongrowing_native"),gp=obj("growing_peer_review"),gi=obj("growing_peer_index"),a=obj("author_checks"),v=obj("author_review");
  need(native.selected.source.git_blob===I.roles.nongrowing_supplier&&native.status==="THREEPASS_EXACT_SELECTED_TARGET","accepted nongrowing source binding");
  need(native.stages.length===3&&native.stages.every(s=>s.status==="PASS"),"saved native three-stage receipt; not executed");
  need(gp.selected.source.computed_git_blob===I.roles.growing_supplier&&gp.selected.audit.computed_git_blob===I.roles.growing_audit,"same previously reviewed growing pair");
  need(gi.review.computed_git_blob===I.roles.growing_peer_review,"exact growing peer join");
  need(gp.operations.independent_comparisons===1&&gp.operations.first_pass_groups===9&&gp.operations.native===0,"prior growing source-only receipt");
  need(a.total===11&&a.passed===11&&Array.isArray(a.failed)&&a.failed.length===0,"saved author first11");
  need(v.first_comparison.invocations===1&&v.source_edits_after_first===0&&v.audit_edits_after_first===0,"author history");
  need(obj("author_intent").prior_invocations===0,"author intent history");
  const imports=uncomment(S).split("\n").filter(x=>x.startsWith("import "));
  need(imports.join("\n")==="import P196.Direct196Nongrowth.LFourFourEightNineEighteenGrowing\nimport P196.Direct196Nongrowth.LEightPrefixesGrowingMParents","exact two imports");
  need(I.operations.native===0&&I.operations.author_replay===0&&I.operations.supplier_peer_replay===0&&I.operations.inverse_enumeration===0&&I.operations.rank_propagation===0,"review limits");
 });
 return{schema:"p196-L448918-independent433-checks-v1",selected:I.selected,observations:obs,total:obs.length,passed:obs.filter(x=>x.pass).length,failed:obs.filter(x=>!x.pass).length,status:obs.every(x=>x.pass)?"PASS_SOURCE_API":"REVIEW_FAILURE_REQUIRES_CLASSIFICATION",comparison_invocations:1,native:0,author_replay:0,supplier_peer_replay:0,inverse_enumeration:0,rank_propagation:0,qualification:"Only this composition's static source/API joins are compared. Existing supplier proofs and native receipts are not replayed."};
}

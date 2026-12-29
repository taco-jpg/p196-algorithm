function runActualJKIndependent433(inputWrapper,U){
 const I=JSON.parse(inputWrapper.body),obs=[];
 const id=s=>U.rawIdentity(U.utf8Encode(s,33554432));
 const same=(a,b)=>a.bytes===b.bytes&&(a.computed_git_blob??a.git_blob)===(b.computed_git_blob??b.git_blob)&&a.sha256===b.sha256;
 const norm=s=>s.replace(/\s+/g,"");
 const body=role=>{const w=I.pool[I.roles[role]];if(!w)throw Error("Missing role "+role);return w.body;};
 const record=role=>I.pool[I.roles[role]].record;
 const need=(x,msg)=>{if(!x)throw Error(msg);};
 const eq=(a,b,msg)=>need(a===b,msg);
 const count=(s,q)=>{let n=0,p=0;while((p=s.indexOf(q,p))>=0){n++;p+=q.length;}return n;};
 const group=(name,f)=>{try{const evidence=f();obs.push({name,pass:true,evidence});}catch(e){obs.push({name,pass:false,error:String(e)});}};
 const parse=Function(body("declaration_parser")+";return parseDH16Declaration;")();
 const auditParse=Function(body("audit_parser")+";return parseZeroSixteenAudits437;")();
 const endpoint="global_not_nine_three_nongrowing_zero_ten_sixteenth_seventeenth_ancestors";
 const fq="Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenSixteenthSeventeenthAncestors."+endpoint;
 const parentEndpoint="global_not_nine_three_nongrowing_zero_ten_fourteenth_fifteenth_ancestors";
 const parentFq="Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenFourteenthFifteenthAncestors."+parentEndpoint;
 const sjFq="P196.Direct196Nongrowth.ITwoPrefixesSixJParents.i_two_prefixes_six_j_parents";
 const jkFq="P196.Direct196Nongrowth.JSixPrefixesNongrowingKParents.j_six_prefixes_nongrowing_k_parents";
 const D=parse(body("source"),endpoint),Old=parse(body("original_source"),endpoint),P=parse(body("parent_source"),parentEndpoint);
 const AJ=auditParse(body("audit")),OA=auditParse(body("original_audit"));
 const SJ=parse(body("sixJ_source"),"i_two_prefixes_six_j_parents"),KJ=parse(body("JK_source"),"j_six_prefixes_nongrowing_k_parents");
 const OSJ=parse(body("sixJ_original_source"),"i_two_prefixes_six_j_parents");
 const rename=(s,map)=>s.replace(/\b[A-Za-z_][A-Za-z0-9_']*\b/g,x=>Object.prototype.hasOwnProperty.call(map,x)?map[x]:x);
 const WJ=rename(SJ.result,{j:"sixteenthDigit",i:"fifteenthDigit",J:"R16",K:"S"});
 const OJ=rename(OSJ.result,{j:"sixteenthDigit",i:"fifteenthDigit",J:"R16",K:"S"});
 const WK=rename(KJ.result,{k:"seventeenthDigit",j:"sixteenthDigit",Q:"R17",J:"R16"});
 function balance(s){const opens="([{⟨",closes=")]}⟩",stack=[];for(let k=0;k<s.length;k++){const a=opens.indexOf(s[k]),b=closes.indexOf(s[k]);if(a>=0)stack.push(a);else if(b>=0){if(stack.pop()!==b)return false;}}return stack.length===0;}
 function firstAnd(s){let d=0;for(let k=0;k<s.length;k++){if("([{⟨".includes(s[k]))d++;else if(")]}⟩".includes(s[k]))d--;else if(s[k]==="∧"&&d===0)return[s.slice(0,k).trim(),s.slice(k+1).trim()];}throw Error("No first outer conjunction");}
 function patchForward(s,spans){for(const e of [...spans].sort((a,b)=>b.offset_UTF16-a.offset_UTF16)){eq(s.slice(e.offset_UTF16,e.offset_UTF16+e.deleted.length),e.deleted,"forward removed text");s=s.slice(0,e.offset_UTF16)+e.inserted+s.slice(e.offset_UTF16+e.deleted.length);}return s;}
 function patchBack(s,spans){const sorted=[...spans].sort((a,b)=>a.offset_UTF16-b.offset_UTF16);for(let i=sorted.length-1;i>=0;i--){const e=sorted[i],at=e.offset_UTF16+sorted.slice(0,i).reduce((n,x)=>n+x.inserted.length-x.deleted.length,0);eq(s.slice(at,at+e.inserted.length),e.inserted,"reverse inserted text");s=s.slice(0,at)+e.deleted+s.slice(at+e.inserted.length);}return s;}
 group("01 exact direct input and selected identities",()=>{
  need(same(id(inputWrapper.body),inputWrapper.record),"input identity");
  for(const[h,w]of Object.entries(I.pool)){need(same(id(w.body),w.record),"body "+h);eq(w.record.computed_git_blob??w.record.git_blob,h,"pool key");}
  eq(Object.keys(I.pool).length,I.whole_body_count,"body count");
  eq(record("source").computed_git_blob,"1ec4b81dc1185f105e2d37171d3f4a35babe39ce","selected source");
  eq(record("audit").computed_git_blob,"4bea0a21f634cb3af68eaf6aef193b6af590fadb","selected audit");
  return{whole_direct_bodies:I.whole_body_count,selected:"counter1",old_bodies_preserved:true};
 });
 group("02 exact donor-driven four insertions and complete inverse",()=>{
  const R=JSON.parse(body("actual_repair")),donor=JSON.parse(body("donor_repair"));
  eq(R.pairs.length,2,"actual pairs");eq(R.pairs.reduce((n,p)=>n+p.spans.length,0),4,"actual positions");
  for(const[p,oldRole,newRole]of [[R.pairs[0],"original_source","source"],[R.pairs[1],"original_audit","audit"]]){
   eq(p.spans.length,2,"two copies");need(p.spans.every(e=>e.deleted===""&&e.inserted===")"),"one closing character");
   eq(patchForward(body(oldRole),p.spans),body(newRole),"complete forward");
   eq(patchBack(body(newRole),p.spans),body(oldRole),"complete reverse");
  }
  for(const w of Object.values(R.bodies))need(same(id(w.body),w.record),"inverse whole body");
  eq(donor.edits.length,2,"donor edits");
  for(const e of donor.edits){const oldRole=e.file==="source"?"sixJ_original_source":"sixJ_original_audit",newRole=e.file==="source"?"sixJ_source":"sixJ_audit";eq(count(body(oldRole),e.old),1,"unique donor boundary");eq(body(oldRole).replace(e.old,e.replacement),body(newRole),"literal donor successor");}
  eq(body("source").split(WJ).join(OJ),body("original_source"),"two source copies only");
  eq(body("audit").split(WJ).join(OJ),body("original_audit"),"two audit copies only");
  return{pairs:2,stages:2,positions:4,whole_before_after_bodies:4,all_other_bytes_literal:true};
 });
 group("03 repaired complete types, original caller and full audits",()=>{
  eq(D.header,P.header,"original parent header");eq(D.header,Old.header,"original selected header");eq(D.args.length,8,"full8");
  need(balance(D.result)&&balance(D.proof),"selected type/proof delimiters");
  eq(AJ.length,2,"two imported audits");
  need(AJ.every(a=>balance(a.result)&&balance(a.header)),"full audit delimiters");
  eq(AJ[0].header,D.header,"full8 audit header");eq(AJ[0].result,D.result,"full8 complete result");
  eq(AJ[0].header,OA[0].header,"old full8 header");eq(AJ[1].header,OA[1].header,"old full17 header");eq(AJ[1].args.length,17,"full17");
  eq(norm(AJ[0].proof),norm("by exact "+fq+" t ell W d e g hCommon hK3"),"full8 call");
  eq(norm(AJ[1].proof),norm("by exact ("+fq+" t ell W d e g hCommon hK3).2 p L hHistory hEleven hcU hcT hcR hZero hGTen"),"full17 call");
  need(body("source").includes("#print axioms "+fq)&&body("audit").includes("#print axioms "+fq),"axiom queries");
  return{original_arguments:8,applied_audit:17,balanced_current_results:true,mathematical_clauses_preserved:true};
 });
 group("04 whole parent and SAME156 to172 witness preservation",()=>{
  const parts=firstAnd(D.result);eq(parts[0],"("+P.result+")","whole parent first conjunct");
  const returned="∀ (p : Nat→Nat) (L : Nat), EarlierHistory t W g p L → columnSum g W 0=11 → carry (columnSum p L) L=0 → carry (T (columnSum p L) L) L=0 → carry (R (columnSum p L) L) L=0 → columnSum g W 1=0 → columnSum g W 2=10 →";
  eq(norm(parts[1]),norm(returned+AJ[1].result),"exact returned selected result");
  const PA=auditParse(body("parent_audit"))[1];need(AJ[1].result.startsWith(PA.result+"\n        ∧ ∃ (sixteenthDigit"),"whole156 selected prefix");
  const start=D.proof.indexOf("  obtain ⟨a,N,ha"),end=D.proof.indexOf("⟩ :=\n    hParent.2",start);
  need(start>=0&&end>start,"parent obtain");const obtained=D.proof.slice(start+"  obtain ⟨".length,end).split(",").map(x=>x.trim());
  eq(JSON.stringify(obtained),JSON.stringify(I.retained_names),"same obtained156");
  const last=D.proof.lastIndexOf("  exact ⟨a,N,ha"),lastEnd=D.proof.indexOf("⟩",last);
  need(last>=0&&lastEnd>last,"return tuple");const returnedNames=D.proof.slice(last+"  exact ⟨".length,lastEnd).split(",").map(x=>x.trim());
  eq(JSON.stringify(returnedNames),JSON.stringify([...I.retained_names,...I.new_names]),"same returned172");
  eq(I.retained_names.length,156,"156");eq(I.new_names.length,16,"16");
  eq(count(D.proof,parentFq),1,"one parent call");
  return{retained:156,appended:16,parent_calls:1,new_caller_premises:0};
 });
 group("05 complete repaired supplier interfaces and exact ordered calls",()=>{
  eq(SJ.args.length,12,"sixJ arity");eq(KJ.args.length,12,"JK arity");
  const SJA=auditParse(body("sixJ_audit"))[0],KA=auditParse(body("JK_audit"))[0];
  eq(SJA.header,SJ.header,"sixJ audit header");eq(SJA.result,SJ.result,"sixJ audit full result");eq(KA.header,KJ.header,"JK audit header");eq(KA.result,KJ.result,"JK full result");
  eq(count(D.result,WJ),1,"whole J in theorem");eq(count(D.proof,WJ),1,"whole J in local type");eq(count(AJ[0].result,WJ),1,"whole J full8");eq(count(AJ[1].result,WJ),1,"whole J full17");
  eq(count(D.result,WK),1,"whole K in theorem");eq(count(D.proof,WK),1,"whole K in local type");
  eq(count(D.proof,sjFq),1,"one sixJ call");eq(count(D.proof,jkFq),1,"one JK call");
  const jc=sjFq+" 196 (t-15) (by decide : 0<196) (Nat.le_trans (by decide : 6≤7) hIAge) sixteenthDigit fifteenthDigit R16 S hJPrevious hFifteenthCanon (Nat.le_trans (by decide : 5≤27) hS27) ⟨hI0,hI1,hI2,hI3,hI4⟩";
  const kc=jkFq+" 196 (t-16) (by decide : 0<196) (Nat.le_trans (by decide : 1≤6) hJAge) seventeenthDigit sixteenthDigit R17 R16 hKPrevious hSixteenthCanon (Nat.le_trans (by decide : 5≤27) hR16_27) ⟨hJ0,hJ1,hJ2,hJTail⟩";
  need(norm(D.proof).includes(norm(jc))&&norm(D.proof).includes(norm(kc)),"exact full12 spans");
  need(norm(WJ).includes(norm("∀ k, k < S → nextColumns (columnSum sixteenthDigit R16) R16 k = columnSum fifteenthDigit S k")),"J full map domain");
  need(norm(WK).includes(norm("∀ a, a < R16 → nextColumns (columnSum seventeenthDigit R17) R17 a = columnSum sixteenthDigit R16 a")),"K full map domain");
  return{new_full12_calls:2,whole_supplier_conclusions:true,free_J_back5_retained:true,tail_correlations:6};
 });
 group("06 actual clocks, raw width bounds and five small helpers",()=>{
  const names=[...body("source").matchAll(/^private theorem ([A-Za-z0-9_]+)/gm)].map(x=>x[1]);
  eq(JSON.stringify(names),JSON.stringify(I.expected.helpers),"all five helper names");
  for(const n of names)eq(parse(body("source"),n).declaration,parse(body("original_source"),n).declaration,"unchanged manually assessed helper "+n);
  need(!/\bomega\b/.test(D.proof),"no public omega");
  eq(count(D.proof,"DecimalWidthGrowth.numeric196_width_bounds"),2,"two actual width suppliers");
  for(const s of ["numeric196_width_bounds (t-16)","numeric196_width_bounds (t-17)","sixteenth_width t R16 hCommon.1 hSixteenthLower","seventeenth_width t R17 hCommon.1 hSeventeenthLower","rw [hIClock]","rw [hJClock]","hFifteenthProfile hSeven hMinimal hF16"])need(norm(D.proof).includes(norm(s)),"clock/width use "+s);
  need(norm(AJ[1].result).includes(norm("Canonical (orbit 196 (t-16)) sixteenthDigit R16 ∧ 27≤R16")),"raw J27");
  need(norm(AJ[1].result).includes(norm("Canonical (orbit 196 (t-17)) seventeenthDigit R17 ∧ 26≤R17")),"raw K26");
  return{helpers:5,max_Nat_values:3,raw_J:27,raw_K:26,new_public_solver_calls:0};
 });
 group("07 conditional widths and exact middle-pair carry joins",()=>{
  const pr=norm(D.proof);
  for(const s of ["have hKSame : R17=R16 := hWholeK.2.2.1","even_ancestor_indices S R16 j hIJWidth hSForm hj4","even_ancestor_lower R16 j hR16_27 hR16Form","even_ancestor_indices S R17 j hIToKWidth hSForm hj4","have hR17_28 : 28≤R17 := by rw [hKSame] exact hR16_28"])need(pr.includes(norm(s)),"width join "+s);
  for(const r of ["J","K"]){
   const digit=r==="J"?"sixteenthDigit":"seventeenthDigit",width=r==="J"?"R16":"R17",adm=r==="J"?"hSixteenthAdm":"hSeventeenthAdm";
   need(pr.includes(norm("have hPair := "+adm+".2.2.2.1 (j-2) h"+r+"Left")),"symmetry inlet "+r);
   for(const suffix of ["Mirror","Center","PreviousIndex","NextIndex"])need(pr.includes(norm(suffix==="Mirror"?"simpa only [h"+r+suffix+"] using hPair":"rw [h"+r+suffix+"]")),"reflected rewrite "+r+suffix);
   for(const s of ["28≤"+width,width+"=2*j-2","columnSum "+digit+" "+width+" (j-2)=columnSum "+digit+" "+width+" (j-1)","backCarry (columnSum "+digit+" "+width+") "+width+" (j-1)=carry (columnSum "+digit+" "+width+") (j-1)"])need(norm(AJ[1].result).includes(norm(s)),"complete returned center "+s);
  }
  const F=body("foundation");need(F.includes("def backCarry (q : Nat → Nat) (L i : Nat) : Nat := carry q (L - i)"),"exact backCarry provider");
  need(F.includes("(∀ i, i < L → q i = q (L - 1 - i))"),"exact symmetry provider");
  return{conditional_j_lower:15,conditional_widths:[28,28],width_formula:"2*j-2",middle_pair:true,reflected_rewrites:6};
 });
 group("08 preserved defect, original outcomes and exact late dependency joins",()=>{
  const oldChecks=JSON.parse(body("author_checks"));eq(oldChecks.passed,32,"author32");eq(oldChecks.total,32,"author total");eq(oldChecks.comparison_ordinal,1,"original first");
  const blocked=JSON.parse(body("blocked_review"));eq(blocked.status,"BLOCKED_KNOWN_COPIED_DELIMITER_DEFECT","blocked history");eq(blocked.comparison.new_independent_invocations,0,"no blocked checker");
  const jr=JSON.parse(body("JK_counter_inverse"));eq(jr.counterexample.x,19,"original false helper x");eq(jr.counterexample.c,2,"original false helper c");eq(jr.counterexample.b,0,"original false helper b");eq(jr.after_body,body("JK_source"),"corrected JK whole body");
  const peer=JSON.parse(body("late_JK_peer_review"));eq(peer.selected.source.computed_git_blob,record("JK_source").computed_git_blob,"late JK selects body");eq(peer.comparison.first_result,"9/9 PASS on repaired source","late closure status");
  const n=JSON.parse(body("donor_native"));eq(n.status,"THREEPASS_EXACT_SELECTED_TARGET","native donor status");eq(n.selected.source.git_blob,record("sixJ_source").computed_git_blob,"native selected donor");eq(n.selected.audit.git_blob,record("sixJ_audit").computed_git_blob,"native donor audit");eq(n.A172_execution,0,"no wrapper native");need(n.stages.length===3&&n.stages.every(x=>x.status==="PASS"&&x.exit_code===0),"three donor stages");
  return{original32_preserved:true,blocked_original_preserved:true,JK_defect_history_preserved:true,donor_native_only:true,wrapper_native:0};
 });
 return{schema:"p196-actual-JK-independent433-counter1-checks-v1",status:obs.every(x=>x.pass)?"PASS":"FAIL",observations:obs,passed:obs.filter(x=>x.pass).length,total:obs.length,failed:obs.filter(x=>!x.pass),qualification:"One new bounded direct text/API comparison. This code performs no Lean/native, inverse relation, rank, row or ancestor evaluation.",native:0,author_replay:0,ancestor_replay:0,rank_propagation:0,inverse_evaluation:0};
}

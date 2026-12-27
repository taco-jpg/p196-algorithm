
const checks=[];
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const pin=s=>({bytes:HASH.utf8(s).length,sha256:HASH.sha256(HASH.utf8(s)),git_blob:HASH.gitBlob(HASH.utf8(s))});
function check(id,ok,evidence){checks.push({id,pass:!!ok,evidence});if(!ok)throw Error(id);}
function balanced(s){
 const st=[];let comment=0,string=false;
 for(let i=0;i<s.length;i++){
  if(comment){if(s.slice(i,i+2)==="/-"){comment++;i++;}else if(s.slice(i,i+2)==="-/"){comment--;i++;}continue;}
  if(string){if(s[i]==="\\")i++;else if(s[i]==='"')string=false;continue;}
  if(s.slice(i,i+2)==="/-"){comment++;i++;continue;}
  if(s.slice(i,i+2)==="--"){const p=s.indexOf("\n",i);if(p<0)break;i=p;continue;}
  if(s[i]==='"'){string=true;continue;}
  if("([{".includes(s[i]))st.push(s[i]);
  if(")]}".includes(s[i]))if("([{".indexOf(st.pop())!==")]}".indexOf(s[i]))return false;
 }
 return st.length===0&&comment===0&&!string;
}
function args(type){
 const d=type.slice(0,type.indexOf(" :\n"));let depth=0,start=0,names=[];
 for(let i=0;i<d.length;i++){if(d[i]==="("){if(depth===0)start=i+1;depth++;}
  if(d[i]===")"){depth--;if(depth===0){const b=d.slice(start,i);const c=b.indexOf(":");if(c>=0)names.push(...b.slice(0,c).trim().split(/\s+/));}}}
 return names;
}
function publicHeaders(s){
 const out=[];
 for(const m of s.matchAll(/^theorem (\w+)/gm)){
  const end=s.indexOf(" := by",m.index);
  if(end<0)throw Error("theorem body separator");
  out.push(s.slice(m.index,end));
 }
 return out;
}
function imports(s){return [...s.matchAll(/^import (\S+)$/gm)].map(m=>m[1]);}
function pred(p){
 let states=[{word:[],low:[0],back:[0]}];
 for(const v of p){
  const ns=[];
  for(const st of states)for(let a=0;a<19;a++)for(let z=0;z<2;z++){
   const low=st.low[st.low.length-1],back=st.back[st.back.length-1];
   if(Math.floor((a+z)/10)===back&&(a+low)%10+(a+z)%10===v)
     ns.push({word:[...st.word,a],low:[...st.low,Math.floor((a+low)/10)],back:[...st.back,z]});
  }
  states=ns;
 }
 return states.filter(st=>st.word[0]>0);
}
const g=INPUT.generic,a=INPUT.actual,gm=INPUT.generic_metadata,am=INPUT.actual_metadata;
check("data-only",same(INPUT.scope,{native:0,host:0,provider_originals:0,refs:0,independent_review:false,mathematical_search:"Only the already-retained twelve prefix nodes and forty guarded sixth-prefix rows are reconstructed. These are necessary-prefix carry paths, not whole admissible words or actual196 occurrences."}),INPUT.scope);
for(const c of INPUT.contexts){
 const p=pin(c.text);
 check("context-byte-pin:"+c.path,p.bytes===c.pin.bytes,c.pin.bytes);
 check("context-sha256:"+c.path,p.sha256===c.pin.sha256,c.pin.sha256);
 check("context-git:"+c.path,p.git_blob===c.pin.git_blob,c.pin.git_blob);
}
const ctx=n=>INPUT.contexts.find(x=>x.path.endsWith("/"+n)||x.path===n);
for(const [name,body,p] of [["generic-source",g.source,gm.source],["generic-audit",g.audit,gm.audit],["actual-source",a.source,am.source],["actual-audit",a.audit,am.audit]]){
 check("pin:"+name,same(pin(body),p),p);
 check("balanced:"+name,balanced(body),true);
 check("no-holes:"+name,!/\bsorry\b|\badmit\b|^\s*axiom\b/m.test(body),true);
}
check("generic-source-construction",g.source===g.prelude+g.checked+g.outer+g.scalar+g.type1+g.proof1+g.type2+g.proof2+g.suffix,pin(g.source));
check("actual-source-construction",a.source===a.prelude+a.type+a.proof+a.suffix,pin(a.source));
check("generic-imports",same(imports(g.source),gm.imports),gm.imports);
check("actual-imports",same(imports(a.source),am.imports),am.imports);
check("generic-full2",same(publicHeaders(g.source),[g.type1,g.type2]),2);
check("actual-full1",same(publicHeaders(a.source),[a.type]),1);
for(const [label,source] of [["generic",g.source],["actual",a.source]]){
 for(const option of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])
  check(label+"-option-"+option,source.includes(option),option);
 check(label+"-no-native-decide",!source.includes("native_decide"),true);
}
for(const [label,type,at,count] of [["generic-prefix",g.type1,g.auditType1,5],["generic-sixth",g.type2,g.auditType2,5],["actual",a.type,a.auditType,24]]){
 check(label+"-arity",args(type).length===count,args(type));
 check(label+"-audit-arity",args(at).length===count,args(at));
 check(label+"-domain-audit-match",same(args(type),args(at)),count);
 check(label+"-type-balance",balanced(type),true);
 check(label+"-audit-type-balance",balanced(at),true);
}
check("metadata-full2",gm.full_endpoint_count===2&&same(gm.public_argument_counts,[5,5]),gm.public_argument_counts);
check("metadata-full24",am.full_endpoint_count===1&&same(am.public_argument_counts,[24]),am.public_argument_counts);
for(const [index,e] of gm.endpoints.entries()){
 check("generic-metadata-type-"+index,e.full_type===[g.type1,g.type2][index],e.name);
 check("generic-metadata-audit-"+index,e.audit_full_type===[g.auditType1,g.auditType2][index],e.arguments);
}
check("actual-metadata-type",am.endpoints[0].full_type===a.type,am.endpoints[0].name);
check("actual-metadata-audit",am.endpoints[0].audit_full_type===a.auditType,am.endpoints[0].arguments);
const old=ctx("ElevenOlderIncomingBranches.lean").text;
const outStart=old.indexOf("private theorem source_outer_test_nongrowth");
const outEnd=old.indexOf("\ntheorem numeric_forced_nongrowth",outStart);
check("accepted-private-helper-literal",g.outer===old.slice(outStart,outEnd)+"\n",ctx("ElevenOlderIncomingBranches.lean").pin.git_blob);
check("accepted-actual-membership-api",ctx("ActualPrefix.lean").text.includes("theorem actual_mem_prefixPredecessors (q : Nat → Nat) (L k : Nat)\n    (ha : Admissible L q) (hk0 : 0 < k) (hk : k ≤ L)"),"q,L,k,ha,hk0,hk");
check("prefix-api-call",g.proof1.includes("actual_mem_prefixPredecessors q W 5 ha (by decide) hW"),true);
check("old-even-api-has-extra-zero-cuts",ctx("PrefixObstruction.lean").text.includes("(hl : carry q i = 0) (hh : carry q (L - i) = 0)"),"General actual-bit transport is needed.");
const growthLine=old.match(/^def growthSources : List Word := (.+)$/m)[1];
const growth=JSON.parse(growthLine);
check("growthSources-literal",g.growthLiteral==="("+JSON.stringify(growth)+" : List Word)",growth);
check("growthSources-outer13",growth.every(p=>p.length===5&&p[0]===13),12);
check("accepted-shape-projection",g.proof1.includes("ElevenOlderIncomingBranches.checked_rows.2.2.1"),true);
check("outer-greater-ten-proof",g.proof1.includes("source_outer_test_nongrowth q W ha (Or.inl (by omega))")&&g.proof1.includes("change nextColumns q W 0=13 at hOuter"),true);
check("outer-growth-impossible",ctx("LychrelDigitSums.lean").text.includes("nextColumns q L 0 + 10 * carry q 1 = q 0 + 1"),"Accepted next_column_overflow_outer.");
const computedPairs=[];
for(let i=0;i<growth.length;i++){
 const row=INPUT.bounded_assessment.prefix[i],actual=pred(growth[i]);
 check("five-input-"+i,same(row.J,growth[i])&&row.index===i,row.J);
 check("five-exact-paths-"+i,same(actual,row.preimages),actual);
 for(const s of actual)computedPairs.push([growth[i],s.word]);
}
check("all-twelve-predecessor-pairs",same(g.pairs,computedPairs)&&computedPairs.length===12,12);
check("pair-literal-source",g.prelude.includes("def firstPredecessorPairs : List (Word × Word) := "+g.pairLiteral),pin(g.pairLiteral));
check("pair-literal-reconstruction",g.pairLiteral==="["+computedPairs.map(([p,s])=>"(["+p.join(",")+"],["+s.join(",")+"])").join(",")+"]",true);
const empty=INPUT.bounded_assessment.prefix.filter(r=>r.preimages.length===0).map(r=>r.J);
check("two-exact-empty-prefixes",same(empty,[[13,7,17,2,18],[13,16,17,11,18]]),empty);
check("ten-surviving-J-nodes",INPUT.bounded_assessment.prefix.filter(r=>r.preimages.length>0).length===10,10);
check("first-nine-wrap-retained",g.pairs.some(([p,s])=>same(p,[13,7,17,2,9])&&same(s,[6,13,18,0,9]))&&g.pairs.some(([p,s])=>same(p,[13,7,17,2,9])&&same(s,[6,13,18,0,14])),true);
check("second-nine-wrap-retained",g.pairs.some(([p,s])=>same(p,[13,16,8,2,9])&&same(s,[6,18,3,11,9]))&&g.pairs.some(([p,s])=>same(p,[13,16,8,2,9])&&same(s,[6,18,3,11,4])),true);
check("checked-pairs-use-accepted-inverse",g.checked.includes("(SevenColumn.prefixPredecessors p).all")&&g.checked.includes("(p,s) ∈ firstPredecessorPairs")&&g.checked.includes("decide (p ≠ [13,7,17,2,18] ∧ p ≠ [13,16,17,11,18]"),true);
check("first-result-retains-pair",g.type1.includes("(wordPrefix (nextColumns q W) 5,wordPrefix q 5) ∈ firstPredecessorPairs"),true);
let sixPaths=0;const byF={6:0,15:0},sixValues={2:new Set(),4:new Set(),11:new Set(),13:new Set()};
for(let i=0;i<INPUT.bounded_assessment.sixth.length;i++){
 const r=INPUT.bounded_assessment.sixth[i],p=pred(r.J);
 check("sixth-exact-paths-"+i,same(p,r.preimages),{J:r.J,F5:r.F5,paths:p.length});
 check("sixth-guard-"+i,(r.F5===6&&[2,11].includes(r.J[5])||r.F5===15&&[4,13].includes(r.J[5]))&&(r.J[4]===18||[2,4].includes(r.J[5])),true);
 for(let z=0;z<p.length;z++){
  const s=p[z],j5=r.J[5],x=s.word[5],l=s.low[5],c=s.low[6],b=s.back[5],d=s.back[6];
  const good=j5===2?x+l===1+10*b&&c===b&&d===l:
     j5===4?x+l===2+10*b&&c===b&&d===l:
     j5===11?x===5+10*b&&c===b&&d+l===1:
     j5===13?x===6+10*b&&c===b&&d+l===1:false;
  check("sixth-correlated-carries-"+i+"-"+z,good,{J5:j5,K5:x,low5:l,low6:c,back5:b,back6:d});
  sixPaths++;byF[r.F5]++;sixValues[j5].add(x);
 }
}
check("forty-guarded-sixth-rows",INPUT.bounded_assessment.sixth.length===40,40);
check("thirty-six-sixth-paths",sixPaths===36,sixPaths);
for(const t of ["hFront := column_equation q i","hBack := back_column_equation q W i ha.2.2.2.1 hi","hLow := carry_bounded q W ha.2.2.1 i (Nat.le_of_lt hi)","hInner := backCarry_bounded q W (i+1) ha.2.2.1","output_bounded q (W-1-i)","(hEmission.symm.trans hNext)"])
 check("actual-scalar-binding:"+t,g.scalar.includes(t),true);
check("even-scalar-unshifted-carries",g.scalar.includes("x+low = a+10*back ∧ next=back ∧ inner=low"),true);
check("odd-scalar-unshifted-carries",g.scalar.includes("x = a+10*back ∧ next=back ∧ inner+low=1"),true);
check("odd-nine-exception-excluded-by-domain",g.scalar.includes("(hA : 5 ≤ a)"),"The odd helper covers outputs at least 11.");
check("small-private-scalar-only-linear-omega",!g.scalar.includes("%")&&!g.scalar.includes("/10")&&!g.scalar.includes("simp_all"),true);
check("sixth-four-exact-supplier-applications",["even_inverse_actual q W 5 1","even_inverse_actual q W 5 2","odd_large_inverse_actual q W 5 5","odd_large_inverse_actual q W 5 6"].every(s=>g.proof2.includes(s)),true);
const parentType=INPUT.parent_construction.type;
const parentCut=parentType.indexOf(" :\n");
check("entire-original24-domain",a.domain===parentType.slice(0,parentCut).replace("actual196_first_older_sixth_refinement",a.name),24);
check("entire-parent-source-conclusion",a.parentConclusion===parentType.slice(parentCut+" :\n".length),pin(a.parentConclusion));
check("entire-parent-audit-conclusion",a.parentAuditConclusion===INPUT.parent_metadata.endpoints[0].audit_full_type.slice(INPUT.parent_metadata.endpoints[0].audit_full_type.indexOf(" :\n")+" :\n".length),pin(a.parentAuditConclusion));
check("complete-source-parent-inverse",a.type===a.domain+" :\n    ("+a.parentConclusion+"\n    ) ∧\n    ("+a.added+")",true);
const auditAdded=a.added.replaceAll("ElevenOlderIncomingBranches.growthSources",g.growthLiteral).replaceAll("FirstOlderNongrowingPredecessor.firstPredecessorPairs","("+g.pairLiteral+" : List (Word × Word))");
check("complete-audit-parent-inverse",a.auditType===a.domain.replace(/^theorem \S+/,"example")+" :\n    ("+a.parentAuditConclusion+"\n    ) ∧\n    ("+auditAdded+")",true);
check("same469-byte-branch",a.branch===INPUT.parent_construction.same_first_branch_record&&pin(a.branch).bytes===469,pin(a.branch));
check("same-branch-binder-balance",balanced("("+a.branch+")")&&!a.branch.includes("∃ j J")&&!a.branch.includes("13 ≤ L"),true);
check("same-branch-used-in-new-antecedent",a.added.includes("("+a.branch+") →\n      ∃ (k : Nat → Nat) (K : Nat)"),true);
check("no-new-caller-premise",am.new_domain_premises===0&&same(args(a.type),args(parentType)),args(a.type));
check("whole-parent-direct-call",a.proof.includes("ActualElevenFirstOlderSixthColumn.actual196_first_older_sixth_refinement\n      t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent"),true);
check("parent-retained-before-new-claim",a.proof.includes("refine ⟨hParent,?_⟩"),true);
check("same-universal-j-J",a.proof.includes("intro j J hj hFirst")&&a.proof.includes("hParent.2 hrSix hD5 j J hj hFirst"),true);
check("canonical-K-internal",a.proof.includes("DecimalWidthGrowth.numeric196_width_bounds (t-7)")&&a.added.includes("Canonical (orbit 196 (t-7)) k K"),true);
check("time-room-internal",a.proof.includes("have hL13 : 13≤L := hParent.1.2.1")&&a.proof.includes("have ht19 : 19≤t := by omega"),true);
check("exact-time-step",a.proof.includes("rw [show t-7+1=t-6 by omega]"),true);
check("canonical-next-transport",a.proof.includes("representation_next (orbit 196 (t-7)) k (columnSum k K) K hk")&&a.proof.includes("(step (orbit 196 (t-7))) zNext j (nextWidth (columnSum k K) K) J"),true);
check("width-room-derived",a.proof.includes("have hK8 : 8≤K := by\n    unfold nextWidth at hWidth\n    split at hWidth <;> omega"),true);
check("same-physical-edge",a.added.includes("(∀ i, i<J → nextColumns (columnSum k K) K i=columnSum j J i)"),true);
check("same-width-derived-from-NG",a.proof.includes("simpa only [nextWidth,hNG,ite_true] using hWidth"),true);
check("both-generic-five-argument-calls",a.proof.includes("(columnSum k K) K hKAdm (by omega) hPrefixMem")&&a.proof.includes("(columnSum k K) K hKAdm (by omega) hNG"),true);
check("no-guard-promotion",!a.domain.includes("r=6")&&!a.domain.includes("columnSum d L 5=14")&&a.added.includes("(r=6 → columnSum d L 5=14 →"),true);
check("all-four-actual-case-projections",["hSix.1 hTwo","hSix.2.1 hFour","hSix.2.2.1 hEleven","hSix.2.2.2 hThirteen"].every(s=>a.proof.includes(s)),true);
check("sixth-rewrite-retains-actual-index",a.proof.includes("have hKJFive := hKJ 5 (by omega)\n  rw [hKJFive] at hSix"),true);
check("both-F-cases-retained",a.joined.includes("columnSum f U 5=6")&&a.joined.includes("columnSum f U 5=15"),true);
const at1=g.type1.replace(/^theorem first_older_predecessor_prefix/,"example").replaceAll("ElevenOlderIncomingBranches.growthSources",g.growthLiteral).replaceAll("firstPredecessorPairs","("+g.pairLiteral+" : List (Word × Word))");
check("generic-prefix-audit-literal-expansion",at1===g.auditType1,true);
check("generic-sixth-audit-literal",g.type2.replace(/^theorem nongrowing_sixth_four_cases/,"example")===g.auditType2,true);
check("generic-audit-two-examples",(g.audit.match(/^example$/gm)||[]).length===2,2);
check("actual-audit-one-example",(a.audit.match(/^example$/gm)||[]).length===1,1);
check("generic-all-axiom-queries",["first_older_predecessor_prefix","nongrowing_sixth_four_cases"].every(n=>g.source.includes("#print axioms "+n)&&g.audit.includes("#print axioms "+g.module+"."+n)),true);
check("actual-full-axiom-query",a.source.includes("#print axioms "+a.name)&&a.audit.includes("#print axioms "+a.module+"."+a.name),true);
check("explicit-DecimalZeroGap-scope",[g.source,g.audit,a.source,a.audit].every(s=>s.includes("DecimalZeroGap")),true);
check("source-only-parent-status",am.parent.status==="SOURCE_ONLY_R1_INDEPENDENT_253_PLUS_22"&&am.source_only_dependencies.length===3,am.source_only_dependencies);
const findings=[
 "The accepted actual_mem_prefixPredecessors theorem and executable inverse relation are reused; no replacement inverse solver is claimed as a Lean result.",
 "The accepted private outer test is copied literally. A successor outer coefficient 13 forces nongrowth, and the actual caller derives equal width.",
 "The exact twelve growthSources are held accepted bytes; no wider source search or coefficient census is used.",
 "The two J prefixes [13,7,17,2,18] and [13,16,17,11,18] have empty accepted inverse lists.",
 "The surviving table contains twelve (J,K) pairs over ten J prefixes, including both K4=9 wrap alternatives.",
 "Forty already-retained guarded six-column input rows reconstruct exactly, with thirty-six necessary-prefix predecessor paths.",
 "Even J5 outputs 2 and 4 exchange the actual incoming carry bits and preserve the shifted K5+low5 balance.",
 "Odd J5 outputs 11 and 13 preserve the actual outgoing/reflected carry equality and complement the other actual bit; the exceptional output9 lies outside this helper.",
 "The generalized sixth-column helper is needed because the accepted even_no_overflow_inverse requires both incoming carries zero.",
 "All scalar reasoning in the new Lean source is quotient-free linear arithmetic over actual digit/carry equations.",
 "The full original24 actual domain and the whole corrected first-sixth parent conclusion are byte-preserved.",
 "The SAME j/J is universally quantified; its complete469-byte original first-branch record is retained.",
 "The canonical k/K at t-7 is added internally through accepted numeric width/canonical APIs. No prior witness is substituted.",
 "Original L>=13 and the accepted orbit-width upper bound give t>=19, so the t-7 to t-6 step is an interior actual-time relation.",
 "J>=9 and the next-width identity supply K>=8 before the nongrowth result identifies K=J.",
 "The full pointwise K-to-J relation and all four sixth-column conditional formulas remain in the actual conclusion.",
 "The F5=6 and F5=15 joins retain r=6 and D5=14 only as conclusion-side guards.",
 "Literal full audits cover both generic5-argument endpoints and the whole actual24 endpoint; all requested axiom queries are present.",
 "Necessary-prefix paths are not full-word realizations, actual196 occurrences, or contradictions for every retained first-family branch.",
 "All new Lean source and audits remain uncompiled; no native, provider-original, host, ref or main action is claimed."
];
return {schema:"first_older_predecessor_author_data_report_v1",status:"PASS_AUTHOR_DATA_SOURCE_ONLY",independent_review:false,checks_total:checks.length,checks_passed:checks.filter(x=>x.pass).length,findings_total:findings.length,checks,findings,source_pins:{generic:gm.source,actual:am.source},audit_pins:{generic:gm.audit,actual:am.audit},finite_data:{growth_nodes:growth.length,surviving_nodes:10,pairs:g.pairs.length,guarded_sixth_rows:40,sixth_paths:sixPaths,by_F5:byF,K5_values:Object.fromEntries(Object.entries(sixValues).map(([k,s])=>[k,[...s].sort((x,y)=>x-y)]))},full_endpoints:3,argument_counts:[5,5,24],native:0,host:0,provider_originals:0,refs:0};

"use strict";
function canon(v){return Array.isArray(v)?v.map(canon):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v;}
function same(a,b){return JSON.stringify(canon(a))===JSON.stringify(canon(b));}
function pinEq(a,b){return ["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);}
function declarations(s){
 const d=[...s.matchAll(/^(private )?(theorem|def|abbrev) ([A-Za-z_][A-Za-z0-9_]*)\b/gm)];
 return d.map((m,i)=>{let text=s.slice(m.index,i+1<d.length?d[i+1].index:s.length);
  text=text.split(/^#print axioms/m)[0].split(/^end /m)[0].replace(/\n\/--[\s\S]*?-\/\s*$/,"").trimEnd();
  return {name:m[3],private:!!m[1],kind:m[2],text,index:m.index,line:s.slice(0,m.index).split("\n").length};});
}
function extract(source,audit,module){
 const ds=declarations(source),ps=ds.filter(d=>!d.private),ex=[...audit.matchAll(/^example\b/gm)];
 const r={endpoints:ps.map(d=>module+"."+d.name),full_public_types:{},full_expanded_types:{},raw_public_types:{},raw_expanded_types:{},argument_order:{},explicit_argument_counts:{},calls:{},declarations:ds};
 function args(t){let i=0,ns=[];while(i<t.length){while(/\s/.test(t[i]||"")&&i<t.length)i++;if(t[i]!=="(")break;let st=++i,dep=1,col=-1;
   for(;i<t.length&&dep;i++){if(t[i]==="(")dep++;if(t[i]===")")dep--;if(t[i]===":"&&dep===1&&col<0)col=i;}
   if(dep||col<0)throw Error("Malformed binder");ns.push(...t.slice(st,col).trim().split(/\s+/));}
  if(t[i]!==":")throw Error("Missing result colon");return ns;}
 if(ex.length!==ps.length)throw Error("Imported example count");
 for(let i=0;i<ps.length;i++){const d=ps[i],name=r.endpoints[i],at=d.text.indexOf(d.name)+d.name.length,end=d.text.indexOf(":=",at);
  const es=ex[i].index+ex[i][0].length,ee=audit.indexOf(":=",es),next=i+1<ex.length?ex[i+1].index:audit.length;
  r.raw_public_types[name]=d.text.slice(at,end);r.raw_expanded_types[name]=audit.slice(es,ee);
  r.full_public_types[name]=r.raw_public_types[name].trim();r.full_expanded_types[name]=r.raw_expanded_types[name].trim();
  r.argument_order[name]=args(r.raw_public_types[name]);r.explicit_argument_counts[name]=r.argument_order[name].length;
  const body=audit.slice(ee,next).split(/^#print axioms/m)[0].trim();
  const c=/^:=\s*by\s+exact\s+([A-Za-z0-9_.]+)\s+([\s\S]+)$/.exec(body);
  if(!c)throw Error("Missing exact full imported caller");r.calls[name]={name:c[1],args:c[2].trim().split(/\s+/)};
 }
 return r;
}





function run(I,H){
 const checks=[],check=(name,pass)=>checks.push({name,pass:!!pass}),R=Object.fromEntries(I.references.map(r=>[r.key,r])),get=k=>R[k].content,J=k=>JSON.parse(get(k));
 for(const r of I.references)check("whole immutable text pin "+r.key,r.complete===true&&pinEq(H(r.content),r.hash));
 const S=get("source"),A=get("audit"),api=J("api"),B=J("ACTUAL_SOURCE_BINDING.json"),P=J("PROVENANCE.json"),E=extract(S,A,I.module),D=Object.fromEntries(E.declarations.map(d=>[d.name,d]));
 check("whole source pin",pinEq(H(S),I.source_pin));check("whole audit pin",pinEq(H(A),I.audit_pin));
 check("45 declarations /42 private /3 public",E.declarations.length===45&&E.declarations.filter(d=>d.private).length===42&&E.endpoints.length===3);
 check("public endpoint order",same(E.endpoints,api.endpoints));
 for(const f of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])check("complete independent API map "+f,same(E[f],api[f]));
 check("all qualified imported callers",same(E.calls,api.audit_callers));
 for(let i=0;i<3;i++){const ep=E.endpoints[i];
  check("literal source/audit raw type "+i,E.raw_public_types[ep]===E.raw_expanded_types[ep]);
  check("raw type byte length "+i,H(E.raw_public_types[ep]).bytes===I.expected_raw_bytes[i]);
  check("trimmed type byte length "+i,H(E.full_public_types[ep]).bytes===I.expected_trimmed_bytes[i]);
  check("explicit complete caller "+i,same(E.argument_order[ep],I.expected_argument_orders[i])&&same(E.calls[ep],{name:ep,args:I.expected_argument_orders[i]}));
 }
 check("numeric imported/type/endpoint counts3",api.explicit_imported_types===3&&api.full_type_count===3&&api.full_endpoint_count===3);
 const imports=[...S.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
 check("only Foundation and Prefix Lean imports",same(imports,["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]));
 check("audit imports candidate only",same([...A.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[I.module]));
 check("candidate namespace exact",S.includes("namespace "+I.module)&&S.includes("end "+I.module));
 for(const [label,s] of [["source",S],["audit",A]]){
  check(label+" strict options",["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"].every(x=>s.includes("set_option "+x)));
  check(label+" qualified axiom commands",same([...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),E.endpoints));
 }
 const lean=S.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 check("no sorry/admit/new axiom/native_decide",!/\b(sorry|admit|axiom|native_decide)\b/.test(lean));
 check("no unavailable by_contra/norm_num",!/\b(by_contra|norm_num)\b/.test(lean));
 for(const f of ["reviewed_commit","source_commit","source_origin_commit","source_origin","audit_commit","audit_origin_commit","audit_origin"])check("API string origin "+f,api[f]===I.source_commit);
 for(const k of ["source","audit"]){
  check("API whole "+k+" binding",api[k].commit===I.source_commit&&api[k].path===R[k].path&&pinEq(api[k],R[k].hash));
  check("actual binding "+k,same(B[k],api[k]));
 }
 check("actual core/tree/parent",B.source_core===I.source_commit&&B.source_tree===I.actual_git.source.commit.tree.sha&&B.source_parent===I.actual_git.source.commit.parents[0].sha);
 check("source/audit literal and native pending",B.source_audit_unchanged===true&&B.native_acceptance===false&&api.native_acceptance===false);
 const docs={"API_BINDINGS.json":api,"STATUS.json":J("STATUS.json")},old={"API_BINDINGS.json":J("core_api"),"STATUS.json":J("core_status")},fwd=JSON.parse(JSON.stringify(old)),inv=JSON.parse(JSON.stringify(docs));
 for(const [i,x] of B.documentary_delta.entries()){
  const at=(v,p)=>p.slice(0,-1).reduce((a,k)=>a[k],v),k=x.path.at(-1),f=at(fwd,x.path),r=at(inv,x.path);
  check("document frame"+i+" before/after",same(f[k],x.before)&&same(r[k],x.after));f[k]=x.after;r[k]=x.before;
 }
 check("12 full documentary forward/inverse frames",B.documentary_delta.length===12&&same(fwd,docs)&&same(inv,old));
 for(const [k,g] of Object.entries(I.actual_git)){const rk=k.startsWith("final_")?k.slice(6):k,r=R[rk];
  check("actual Git leaf "+k,!!r&&g.leaf.type==="blob"&&g.leaf.mode==="100644"&&g.leaf.sha===r.hash.git_blob&&g.leaf.size===r.hash.bytes);
  check("actual Git commit/path "+k,g.commit.sha===(k.startsWith("final_")?I.author_final:r.ref)&&g.chain.map(x=>x.path).join("/")===r.path&&g.chain[0].parent_tree===g.commit.tree.sha&&g.chain.every((x,i)=>i===0||x.parent_tree===g.chain[i-1].sha));
 }
 const counts={};check("23 declared literal donors",P.donors.length===23);
 for(const d of P.donors){const k=d.source_commit===R.donor321.ref?"donor321":"donor_ecc",body=declarations(get(k)).find(x=>x.name===d.name);counts[k]=(counts[k]||0)+1;
  check("whole donor "+d.name,body&&D[d.name]&&body.text===d.literal_declaration&&D[d.name].text===body.text&&pinEq(H(body.text),d.pin)&&d.source_commit===R[k].ref&&d.source_path===R[k].path);
 }
 check("donor split20+3",same(counts,{donor321:20,donor_ecc:3}));
 for(const [g,s] of [["genuine321","donor321"],["genuine_ecc","donor_ecc"]]){const v=J(g);
  check("sealed genuine exact source "+g,v.status==="SOURCE_API_PASS_NATIVE_PENDING"&&v.reviewed_commit===R[s].ref&&v.source.commit===R[s].ref&&v.source.path===R[s].path&&pinEq(v.source,R[s].hash));
  check("sealed genuine no native promotion "+g,v.native_acceptance===false&&v.checks_failed===0);
 }
 for(const n of ["Admissible","Canonical","carry_bounded","folded_carry_transition","next_column_no_overflow","next_column_overflow_outer","folded_delay_update","folded_emission_overflow","value_injective","canonical_exists","representation_next","canonical_admissible","decimalLength_of_canonical","numeric196_width_bounds","nextWidth"])
  check("whole Foundation supplier "+n,new RegExp("\\b(?:def|theorem) "+n+"\\b").test(get("foundation")));
 check("Prefix outer nonoverflow obstruction",get("prefix-supplier").includes("theorem no_overflow_outer_ge_two"));
 const has=(n,label,terms)=>check(label,terms.every(t=>D[n]?.text.includes(t)));
 has("NgCell","complete paired quotient/emission definition",["x ≤ 18 ∧ a ≤ 1 ∧ b ≤ 1","a = (x + lo) / 10 ∧ hi = (x + b) / 10","y + 10 * (a + hi) = 2 * x + lo + b"]);
 const scalars=[["ng_one_zero_sixteen","NgCell x 1 0 16 a b","x = 7 ∧ a = 0 ∧ b = 1"],["ng_zero_one_eight","NgCell x 0 1 8 a b","x = 14 ∧ a = 1 ∧ b = 0"],["ng_zero_one_seven","NgCell x 0 1 7 a b","x = 13 ∧ a = 1 ∧ b = 1"],["ng_one_one_fourteen","NgCell x 1 1 14 a b","x = 16 ∧ a = 1 ∧ b = 1"]];
 for(const [n,h,c] of scalars)has(n,"inspected exact scalar "+n,[h,c,"ha01","hb01"]);
 has("five_six_delayed_third_upper","delayed third contribution at most2",["(1+9*a+b)%10 ≤ 2","ha01","hb01"]);
 has("five_six_sixteen_forces_nongrowing","growth exclusion uses SAME third column",["five_six_second_scalar (p 1) a b","five_six_delayed_third_upper a b hab hbb","(p 2+carry p 2)%10+(p 1+b)%10","rw [h2,hs1.1,hl2]"]);
 const profiles=[["incoming_ten_thirteen_twelve_eighteen_profile","[5,6,16,8]","[0,0,0,1,0]","[0,0,1,0,1]","ten_thirteen_forces_nongrowing"],["incoming_five_six_sixteen_eight_profile","[2,13,7,14]","[0,0,1,0,1]","[0,1,0,1,0]","five_six_sixteen_forces_nongrowing"],["incoming_two_thirteen_seven_fourteen_profile","[1,6,13,16]","[0,0,0,1,1]","[0,0,1,1,1]","two_thirteen_forces_nongrowing"]];
 for(const [n,row,lo,hi,ng] of profiles)has(n,"complete NG row/ports/width "+n,[row,lo,hi,ng,"carry p L = 0 ∧ nextWidth p L = L","ng_cell p L 3"]);
 has("one_six_thirteen_third_scalar","third13 quotient and exact value",["b = (x+c)/10","13 = (x+a)%10+(5+9*a+b)%10","x = 8+9*b","ha01","hb01","hc01"]);
 has("one_six_thirteen_sixteen_fourth_scalar","fourth16 quotient/value/carry",["c = (x+t)/10","16 = (x+b)%10+(8+9*b+c)%10","x = 8+9*c ∧ (x+b)/10 = c","hb01","hc01","ht01"]);
 has("one_six_thirteen_low_quotients","two exact low quotients",["(5+9*a+1)/10 = a ∧ (8+9*b+a)/10 = b"]);
 const physical="admissible_one_six_thirteen_sixteen_incoming",standalone="actual196_one_six_thirteen_sixteen_incoming",main="actual196_ten_thirteen_twelve_eighteen_four_predecessors";
 has(physical,"physical overflow forced",["no_overflow_outer_ge_two p L ha hng","carry p L = 1","nextWidth p L = L+1"]);
 has(physical,"four reflected bits from SAME p",["let a := carry p (L-1)","let b := carry p (L-2)","let c := carry p (L-3)","let t := carry p (L-4)"]);
 has(physical,"L4/L5 reflection exclusions",["L = 4 ∨ L = 5","ha.2.2.2.1 0","ha.2.2.2.1 1","rw [hi,hp0,hp3]","rw [hi,hp1,hp3]"]);
 has(physical,"L6 reflection and carry overlap",["L = 6 → b = c ∧ t = a","ha.2.2.2.1 2","rw [hi,hp2,hp3]","L-4 = 2"]);
 has(physical,"L7 even center / named let-bound equalities",["L = 7 → c = 0 ∧ t = b","ha.2.2.2.2 3","rcases hc01 with hzero | hone","rw [hone] at hpar","L-4 = 3"]);
 has(physical,"L8 identical carry index",["L = 8 → t = c","L-4 = 4","exact hl4"]);
 has(physical,"complete reflected vector explicit change",["change [carry p L,a,b,c,t] = [1,a,b,c,t]","rw [hg]"]);
 has(standalone,"actual SAME predecessor complete transport",["actual_predecessor k W d hk hcanon hW","Canonical (orbit 196 (k-1)) s L","∀ i : Nat, i < W","hwidthS.symm.trans hnextS","first_clock_six k L hL6 hclock"]);
 has("growing_eight_middle_sixteen","L8 reflected midpoint emission16",["Admissible 8 p","ha.2.2.2.1 3","nextColumns p 8 4 = 16","(p 4+carry p 4)%10+(p 3+carry p 4)%10","rcases hc01 with hzero | hone"]);
 has("ng_sixteen_one_one_lower","middle16 NG output lower13",["NgCell 16 1 1 y a b",": 13 ≤ y"]);
 has("low_zero_high_one_width_ne_eight","width8 same-index carry conflict",["carry p 4 = 0","carry p (W-4) = 1","W ≠ 8","rw [hi,hl] at hh"]);
 has("fourth_clock_bounds","isolated Nat clock bounds",["2*L ≤ (k-4)+7","9 ≤ k ∧ (10 ≤ W → 15 ≤ k)"]);
 for(const [n,k,w] of [["p",1,"W"],["q",2,"W"],["r",3,"W"],["s",4,"L"]])
  has(main,"SAME actual canonical predecessor "+n,["Canonical (orbit 196 (k-"+k+")) "+n+" "+w,"Admissible "+w+" (columnSum "+n+" "+w+")"]);
 for(const [s,t,w] of [["p","d","W"],["q","p","W"],["r","q","W"],["s","r","L"]])
  has(main,"full pointwise join "+s+" to "+t,["nextColumns (columnSum "+s+" "+w+") "+w+" i = columnSum "+t+" W i"]);
 has(main,"three NG width equalities before substitutions",["hLPW : LP = W := hwidthP.symm.trans hnextP","hLQW : LQ = W := hwidthQ.symm.trans hnextQ","hLRW : LR = W := hwidthR.symm.trans hnextR"]);
 has(main,"subtraction clock shifts normalized",["(k-2)) q W","(k-3)) r W","(k-4)) s L","simpa only [Nat.sub_sub,Nat.reduceAdd]"]);
 has(main,"all positive/strict clocks",["0 < k ∧ 0 < k-1 ∧ 0 < k-2 ∧ 0 < k-3","k-1 < k ∧ k-2 < k-1 ∧ k-3 < k-2 ∧ k-4 < k-3","fourth_clock_steps k hkR"]);
 has(main,"exact width and clock conclusion",["7 ≤ W ∧ W ≠ 8 ∧ W ≠ 9 ∧ 9 ≤ k ∧ (10 ≤ W → 15 ≤ k)","6 ≤ L","L+1 = W","L = W-1"]);
 has(main,"SAME first predecessor fifth cap",["columnSum d W 4 ≤ 17","ng_cell (columnSum p W) W 4 0 1 (columnSum d W 4)","haP h4W hngP hlowP.2.2.2.2 hhighP.2.2.2.2 (hjoinP 4 h4W)"]);
 has(main,"SAME Q high carry forces fifth<=9",["high_transition (columnSum q W) W 4 haQ h4W","rw [hhighQ.2.2.2.2] at hbackQ4","column_le_nine_of_zero_high"]);
 has(main,"W9 SAME S/R/Q midpoint contradiction",["width_nine_predecessor_eight L W hLW h9","growing_eight_middle_sixteen (columnSum s 8) c haS hcb hgS","(hjoinS 4 h4W).symm.trans hmiddle","ng_cell (columnSum r W) W 4 1 1 (columnSum q W 4)","rw [hR4] at hcellR4","ng_sixteen_one_one_lower"]);
 has(main,"final constructor retains all full witnesses/maps/carries",["hnextP,hnextQ,hnextR,hnextS,hjoinP,hjoinQ,hjoinR,hjoinS","hngP,hngQ,hngR,hgS,hD4cap,hpreP,hloP,hhiP,hpreQ,hloQ,hhiQ","hpreR,hloR,hhiR,hpreS,hloS,hhiS,hL6boundary,hL7boundary,hL8boundary"]);
 check("no width7 exclusion or whole row impossibility claim",!E.raw_public_types[E.endpoints[2]].includes("W ≠ 7")&&!/:\s*False\b/.test(E.raw_public_types[E.endpoints[2]]));
 const passed=checks.filter(x=>x.pass).length;
 return {schema:"p196-ten-thirteen-twelve-eighteen-independent-checks-v1",status:passed===checks.length?"PASS":"FAIL",checks_passed:passed,checks_failed:checks.length-passed,checks,coverage:{whole_declarations:45,private:42,public:3,literal_donors:23,new_private:19},checks_are:"Source/API/identity predicates supplement a separate whole mathematical inspection; they are not Lean execution or a scalar census.",operations:I.limitations};
}
module.exports={run,same,pinEq,extract,declarations};

function checkReport(report,I,H,current){
 const checks=[],check=(name,pass)=>checks.push({name,pass:!!pass}),R=Object.fromEntries(I.references.map(r=>[r.key,r])),E=extract(R.source.content,R.audit.content,I.module);
 check("standard independent source/API schema",report.schema==="p196-independent-source-api-review-v1");
 check("exact source-only status/no blockers",report.status==="SOURCE_API_PASS_NATIVE_PENDING"&&report.blockers.length===0);
 for(const f of ["reviewed_commit","source_origin","source_origin_commit","source_commit","audit_origin","audit_origin_commit","audit_commit"])check("SHA string alias "+f,typeof report[f]==="string"&&report[f]===I.source_commit);
 for(const k of ["source","audit"]){
  check("nested full "+k+" binding",report[k].commit===I.source_commit&&report[k].path===R[k].path&&pinEq(report[k],H(R[k].content)));
  check("top-level "+k+" path/pins",report[k+"_path"]===R[k].path&&report[k+"_origin_path"]===R[k].path&&report[k+"_sha256"]===R[k].hash.sha256&&report[k+"_git_blob"]===R[k].hash.git_blob);
 }
 check("source metadata and author lineage",report.source_core_tree===I.actual_git.source.commit.tree.sha&&report.source_binding_commit===I.binding_commit&&report.author_final===I.author_final);
 check("module and endpoint sequence",report.module===I.module&&same(report.endpoints,E.endpoints));
 for(const k of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])check("complete report map "+k,same(report[k],E[k]));
 check("complete imported caller map",same(report.audit_callers,E.calls));
 check("numeric imported/type/endpoint count3",report.explicit_imported_types===3&&report.full_type_count===3&&report.full_endpoint_count===3);
 for(let i=0;i<3;i++){const ep=E.endpoints[i];
  check("report raw/trim bytes "+i,report.complete_raw_type_bytes[ep]===I.expected_raw_bytes[i]&&report.complete_trimmed_type_bytes[ep]===I.expected_trimmed_bytes[i]);
  check("literal source/audit complete type "+i,report.raw_public_types[ep]===report.raw_expanded_types[ep]&&report.full_public_types[ep]===report.full_expanded_types[ep]);
 }
 check("full audit/source type flag",report.full_expanded_audit_matches_public_type_byte_for_byte===true);
 check("complete axiom command sets",same(report.source_axiom_commands,E.endpoints)&&same(report.audit_axiom_commands,E.endpoints));
 check("only two direct Lean imports",same(report.lean_imports,["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]));
 check("current check count and zero failure",report.checks_passed===current.checks_passed&&report.checks_failed===0&&current.checks_failed===0);
 check("45 complete declarations/23 literal donors",report.declaration_scope.whole_declarations===45&&report.declaration_scope.private===42&&report.declaration_scope.public===3&&report.declaration_scope.literal_donors===23&&report.declaration_scope.new_private===19);
 check("complete input counts",report.complete_input_reference_count===I.references.length&&report.complete_input_reference_bytes===I.references.reduce((n,r)=>n+r.hash.bytes,0));
 check("substantive findings passed",report.findings.length>=14&&report.findings.every(f=>f.status==="PASS"&&f.evidence&&f.conclusion));
 check("distinct source author/reviewer",report.independent_review===true&&report.source_author==="verification_access / R134"&&report.reviewer_agent==="v1_minimal_review / Serotine425");
 check("historical utility/review roles disclosed",report.reviewer_participation.includes("Task42")&&report.reviewer_participation.includes("321326"));
 check("two reused genuine scopes without replay/native credit",report.reused_genuine.length===2&&report.reused_genuine.every(g=>g.native_acceptance===false&&g.prior_suite_executions===0));
 check("no native/kernel/Lean parse claim",report.native_acceptance===false&&report.lean_compiler_invoked===false&&report.lean_parse_verified===false&&report.kernel_verified===false&&report.observed_axioms===null&&report.p196_resolved===false);
 check("no candidate correction",report.candidate_source_corrections.length===0);
 check("no original/native/census/author/prior checker execution",["original_requests","native_processes","scalar_enumerations","author_checker_executions","prior_checker_executions"].every(k=>report.operations[k]===0));
 check("width7 explicitly remains open",report.remaining_scope.some(s=>s.includes("width7")));
 const passed=checks.filter(x=>x.pass).length;
 return {schema:"p196-ten-thirteen-twelve-eighteen-report-contract-v1",status:passed===checks.length?"PASS":"FAIL",checks_passed:passed,checks_failed:checks.length-passed,checks};
}
module.exports={run,checkReport,same,pinEq,extract,declarations};

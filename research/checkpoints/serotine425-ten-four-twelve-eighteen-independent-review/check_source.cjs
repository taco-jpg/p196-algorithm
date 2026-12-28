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





function run(input,H){
 const C=[], ck=(name,pass,detail)=>C.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const R=Object.fromEntries(input.references.map(r=>[r.key,r]));
 for(const r of input.references)ck("whole immutable text pin "+r.key,r.complete===true&&pinEq(H(r.content),r.hash));
 const S=R["current:source"].content,A=R["current:audit"].content;
 const x=extract(S,A,input.module),D=Object.fromEntries(x.declarations.map(d=>[d.name,d]));
 const api=JSON.parse(R["current:api"].content),pt=JSON.parse(R["current:public_types"].content),binding=JSON.parse(R["current:binding"].content);
 const dep=JSON.parse(R["current:dependencies"].content),donors=JSON.parse(R["current:donors"].content);
 const norm=s=>s.replace(/\s+/g," ").trim();
 const contains=(name,parts)=>parts.every(p=>norm(D[name].text).includes(norm(p)));
 const sig=name=>D[name].text.slice(0,D[name].text.indexOf(":="));
 const rawBytes=x.endpoints.map(n=>H(x.raw_public_types[n]).bytes),trimBytes=x.endpoints.map(n=>H(x.full_public_types[n]).bytes);
 ck("exact candidate source pin",pinEq(H(S),input.source_pin));
 ck("exact original expanded audit pin",pinEq(H(A),input.audit_pin));
 ck("48 complete declarations /45 private /3 public",x.declarations.length===48&&x.declarations.filter(d=>d.private).length===45&&x.endpoints.length===3);
 ck("three complete raw UTF8 type sizes",same(rawBytes,input.expected_raw_bytes));
 ck("three complete trimmed UTF8 type sizes",same(trimBytes,input.expected_trimmed_bytes));
 ck("all complete source and audit raw types equal",same(x.raw_public_types,x.raw_expanded_types));
 ck("all complete source and audit trimmed types equal",same(x.full_public_types,x.full_expanded_types));
 for(const [i,n] of x.endpoints.entries()){
  ck("nine explicit binders "+n,same(x.argument_order[n],input.expected_argument_orders[i])&&x.explicit_argument_counts[n]===9);
  ck("full exact imported caller "+n,x.calls[n].name===n&&same(x.calls[n].args,x.argument_order[n]));
  ck("actual196 canonical caller and original W5 "+n,x.full_public_types[n].includes("(hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)")&&!x.full_public_types[n].includes("(hk :"));
 }
 for(const [label,obj] of [["API_BINDINGS",api],["PUBLIC_TYPES",pt],["ACTUAL_SOURCE_BINDING",binding.api_fields]]){
  for(const k of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])ck(label+" exact complete "+k,same(obj[k],x[k]));
  ck(label+" all imported caller bodies",label==="PUBLIC_TYPES" ? x.endpoints.every(n=>obj.audit_callers[n]===x.calls[n].name+" "+x.calls[n].args.join(" ")) : same(obj.audit_callers,x.calls));
  ck(label+" numeric full/imported counts",obj.explicit_imported_types===3&&obj.full_type_count===3&&obj.full_endpoint_count===3);
 }
 ck("strict API source aliases are actual commit strings",["source_commit","source_origin_commit","source_origin","reviewed_commit"].every(k=>api[k]===input.source_commit));
 ck("strict API audit aliases are actual commit strings",["audit_commit","audit_origin_commit","audit_origin"].every(k=>api[k]===input.audit_commit));
 for(const role of ["source","audit"]){
  const r=R["current:"+role];
  ck("API exact "+role+" path/hash",api[role].commit===r.ref&&api[role].path===r.path&&pinEq(api[role],r.hash));
  ck("binding exact "+role+" path/hash",binding[role].commit===r.ref&&binding[role].path===r.path&&pinEq(binding[role],r.hash));
 }
 const imports=[...S.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
 ck("exact three imports",same(imports,["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction","P196.Actual196NongrowthAdjacency.TenFourTenGrowingSelection"]));
 ck("dependency list agrees with literal imports",same(imports,dep.lean_imports));
 ck("exact audit import",same([...A.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[input.module]));
 ck("source safety options retained",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"].every(s=>S.includes(s)));
 ck("audit safety options retained",["set_option autoImplicit false","set_option Elab.async false"].every(s=>A.includes(s)));
 const executable=s=>s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 ck("no admitted/native-decided/new-axiom source",!/\b(sorry|admit|native_decide|unsafe|axiom)\b/.test(executable(S).replace(/^#print axioms.*$/gm,"")));
 ck("no known unavailable by_contra or norm_num",!/\b(by_contra|norm_num)\b/.test(executable(S)));
 for(const[label,s]of[["source",S],["audit",A]])ck(label+" three exact fully qualified axiom commands",same([...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),x.endpoints));
 const map42=Object.fromEntries(declarations(R["donor:accepted42"].content).map(d=>[d.name,d]));
 const mapSup=Object.fromEntries(declarations(R["supplier:source"].content).map(d=>[d.name,d]));
 ck("19 literal donor declarations with18 accepted utilities",donors.declaration_count===19&&donors.declarations.length===19&&donors.declarations.filter(d=>d.origin.commit===R["donor:accepted42"].ref).length===18);
 for(const d of donors.declarations){
  const origin=d.origin.commit===R["donor:accepted42"].ref?R["donor:accepted42"]:R["supplier:source"];
  const m=origin===R["donor:accepted42"]?map42:mapSup;
  ck("complete literal donor body "+d.name,D[d.name].text===m[d.name].text);
  ck("actual origin and whole declaration pin "+d.name,d.origin.commit===origin.ref&&d.origin.path===origin.path&&pinEq(d.origin,origin.hash)&&pinEq(H(D[d.name].text),d.whole_declaration_pin));
 }
 const acc=JSON.parse(R["donor:accepted_result"].content),row=acc.accepted.find(r=>r.module==="P196.Actual196NongrowthAdjacency.OneFiveThirteenNineReturnFrontier");
 ck("accepted Task42 row binds literal donor source",acc.transcript_valid===true&&acc.checks_failed===0&&row.original_source_packet_commit===R["donor:accepted42"].ref&&row.source_bytes===R["donor:accepted42"].hash.bytes&&row.source_sha256===R["donor:accepted42"].hash.sha256);
 ck("Task42 accepted compile/replay/audit receipts already present",row.stage_receipts.length===3&&row.stage_receipts.every(s=>s.status==="PASS")&&row.old_module_builds===0&&row.old_module_replays===0);
 ck("accepted Foundation exact whole source",pinEq(R.foundation.hash,dep.accepted_foundation));
 ck("accepted Prefix exact whole source",pinEq(R.prefix.hash,dep.accepted_prefix));
 for(const term of ["def Admissible","theorem actual_overflow_cases","theorem carry_bounded","def nextColumns","def Canonical"]){
  ck("Foundation defining interface present "+term,R.foundation.content.includes(term));
 }
 ck("Prefix no-overflow outer bound present",R.prefix.content.includes("theorem no_overflow_outer_ge_two"));
 const supModule="P196.Actual196NongrowthAdjacency.TenFourTenGrowingSelection";
 const se=extract(R["supplier:source"].content,R["supplier:audit"].content,supModule);
 const sg=JSON.parse(R["supplier:genuine"].content),used=supModule+".actual196_one_five_eleven_fourth_ge_six";
 ck("used supplier complete raw source/audit type",se.raw_public_types[used]===se.raw_expanded_types[used]&&H(se.raw_public_types[used]).bytes===211);
 ck("used supplier exact eight callers",same(se.calls[used],{name:used,args:["k","W","d","hcanon","hW","h0","h1","h2"]}));
 ck("used supplier genuine exact full/raw type",sg.raw_public_types[used]===se.raw_public_types[used]&&sg.full_public_types[used]===se.full_public_types[used]&&sg.raw_expanded_types[used]===se.raw_expanded_types[used]&&sg.full_expanded_types[used]===se.full_expanded_types[used]);
 ck("used supplier genuine current source/audit origins",sg.source_origin===R["supplier:source"].ref&&sg.audit_origin===R["supplier:audit"].ref&&sg.source.path===R["supplier:source"].path&&sg.audit.path===R["supplier:audit"].path&&pinEq(sg.source,R["supplier:source"].hash)&&pinEq(sg.audit,R["supplier:audit"].hash));
 ck("used supplier remains source/API-only",sg.status==="SOURCE_API_PASS_NATIVE_PENDING"&&sg.native_acceptance===false&&sg.checks_failed===0);
 ck("current dependency document binds exact supplier/genuine",dep.direct_source_only_supplier.source.commit===R["supplier:source"].ref&&pinEq(dep.direct_source_only_supplier.source,R["supplier:source"].hash)&&dep.direct_source_only_supplier.genuine_report.commit===R["supplier:genuine"].ref&&pinEq(dep.direct_source_only_supplier.genuine_report,R["supplier:genuine"].hash)&&dep.direct_source_only_supplier.used_public_endpoint===used);
 const main="actual196_ten_four_twelve_eighteen_four_predecessors",maintext=D[main].text;
 ck("supplier used on SAME actual R and original W5",contains(main,["TenFourTenGrowingSelection.actual196_one_five_eleven_fourth_ge_six (k-3) W r hcanR hW hcolsR.1 hcolsR.2.1 hcolsR.2.2.1","rw [hcolsR.2.2.2] at hmin"]));
 ck("only third-cell scalar copied from supplier",donors.declarations.filter(d=>d.origin.commit===R["supplier:source"].ref).map(d=>d.name).join()==="one_five_eleven_third_scalar");
 const proofMarkers={
 one_five_eleven_low_quotients:["(4+9*a+1)/10 = a ∧ (7+9*b+a)/10 = b","rcases ha01 with rfl | rfl <;> rcases hb01 with rfl | rfl"],
 one_five_eleven_nine_fourth_scalar:["_hback : c = (x+t)/10","_hemit : 9 = (x+b)%10+(7+9*b+c)%10","x = 2+9*c ∧ (x+b)/10 = c"],
 one_five_eleven_six_fourth_scalar:["_hback : c = (x+t)/10","_hemit : 6 = (x+b)%10+(7+9*b+c)%10","b = 1 ∧ c = 0 ∧ t = 0 ∧ x = 9 ∧ (x+b)/10 = 1"],
 ten_four_twelve_third_scalar:["_hback : a = (x+b)/10","_hemit : 12 = (x+1)%10+(14+a)%10","x = 7+9*a"],
 seven_reflected_upper:["(7+9*a+b)%10 ≤ 8"],
 ng_one_zero_six:["NgCell x 1 0 6 a b","x = 2 ∧ a = 0 ∧ b = 1"],
 ng_zero_one_nine:["NgCell x 0 1 9 a b","x = 9+5*a ∧ b = 1"],
 ng_one_zero_nine_fourteen:["NgCell x 1 0 (9+5*e) a b","x = 4+5*a+2*e ∧ b = e ∧ a+e ≤ 1"],
 selected_fourth:["_hcompat : f+e ≤ 1","_hmin : 6 ≤ 4+5*f+2*e","f = 1-e ∧ 4+5*f+2*e = 9-3*e"],
 selected_middle_width:["8 ≤ L","carry p 4 = 1-e","carry p (L-4) = e","have hi : L-4 = 4","rw [hi,hl] at hh"],
 one_five_eleven_growing_prefix:["DecimalPrefixObstruction.no_overflow_outer_ge_two","let a := carry p (L-1)","let b := carry p (L-2)","let c := carry p (L-3)","let t := carry p (L-4)","rfl,rfl,rfl,rfl"],
 one_five_eleven_nine_physical:["[10,4+9*a,7+9*b,2+9*c]","[0,1,a,b,c]","[1,a,b,c,t]","(L = 7 → c = 0 ∧ t = b) ∧ (L = 8 → c = t)","rw [hhc,hht] at ht3","simp only [hg,hha,hhb,hhc,hht]"],
 one_five_eleven_six_physical:["[10,4+9*a,16,9]","[0,1,a,1,1]","[1,a,1,0,0]","L = 4 ∨ L = 5 ∨ L = 6 ∨ L = 7 ∨ L = 8","rw [hind,hl4] at hht'","simp only [hg,hha,hhb',hhc',hht']"],
 ten_four_twelve_eighteen_forces_nongrowing:["have hp0 : p 0 = 9","have hl1 : carry p 1 = 0","have hh1 : carry p (L-1) = 1","ten_four_twelve_third_scalar","Nat.mod_lt (p 3+carry p 3)","seven_reflected_upper a b hab hbb"],
 five_two_six_nine_width:["L = 4 ∨ L = 5 ∨ L = 6 ∨ L = 7","ha.2.2.2.1 0","ha.2.2.2.1 1","ha.2.2.2.1 2","ha.2.2.2.2 3"],
 incoming_ten_four_twelve_eighteen_profile:["carry p L = 0 ∧ 8 ≤ L","[5,2,6,9]","[0,0,0,0,0]","five_two_six_nine_width"],
 incoming_five_two_six_nine_profile:["[2,11,2,9+5*e]","[0,0,1,0,e]","[0,1,0,1,1]","five_two_forces_nongrowing","ng_zero_one_nine"],
 incoming_two_eleven_two_nine_fourteen_profile:["f ≤ 1 ∧ f+e ≤ 1","[1,5,11,4+5*f+2*e]","[0,0,0,1,f]","[0,0,1,0,e]","two_eleven_small_third_forces_nongrowing p L 2","ng_one_zero_nine_fourteen"],
 fourth_clock_steps:["0 < k-3","k-1 < k ∧ k-2 < k-1 ∧ k-3 < k-2 ∧ k-4 < k-3"],
 fourth_clock_thirteen:["8 ≤ L","2*L ≤ (k-4)+7","13 ≤ k"],
 fourth_clock_fifteen:["9 ≤ L","2*L ≤ (k-4)+7","15 ≤ k"],
 predecessor_width_eight:["9 ≤ W","L+1 = W","8 ≤ L"],
 successor_width_eight:["7 ≤ L","L+1 = W","8 ≤ W"],
 successor_width_ten:["9 ≤ L","L+1 = W","10 ≤ W"],
 successor_sub_width:["L+1 = W","L = W-1"],
 clock_step:["0 < k","k-1 < k"]
 };
 for(const [n,markers]of Object.entries(proofMarkers))ck("reviewed complete proof structure "+n,contains(n,markers));
 for(const [n,markers]of [
 ["one_five_eleven_nine_physical",["have hr := ha.2.2.2.1 0","have hr := ha.2.2.2.1 1","have hr := ha.2.2.2.1 2","have hpar := ha.2.2.2.2 3","rw [hind',hl3] at hht","rw [hind,hl4] at hht"]],
 ["one_five_eleven_six_physical",["have hr := ha.2.2.2.1 0","have hr := ha.2.2.2.1 1","have hr := ha.2.2.2.1 2","have hpar := ha.2.2.2.2 3","rw [hp3] at hpar","rw [hind,hl4] at hht'"]]
 ])ck("all physical boundary arguments retained "+n,contains(n,markers));
 ck("named carry equalities avoid local-let substitution in physical callers",contains("one_five_eleven_nine_physical",["hha,hhb,hhc,hht","rw [hhc,hht] at ht3"])&&contains("one_five_eleven_six_physical",["hha,hhb,hhc,hht","have hht' : carry p (L-4) = 0 := hht.trans ht0"]));
 ck("numeric low2 rewrite has no redundant next tactic",D.ten_four_twelve_eighteen_forces_nongrowing.text.includes("rw [hp1,hl1]\n    have ht2"));
 for(const n of ["actual196_one_five_eleven_nine_incoming","actual196_one_five_eleven_six_incoming"]){
  ck("actual incoming wrapper uses unique predecessor and whole join "+n,contains(n,["actual_predecessor k W d hk hcanon hW","((hjoin 0 h0W).trans h0)","((hjoin 3 h3W).trans h3)","have hLW : L+1 = W := hwidth.symm.trans hnext","hnext,hjoin"]));
 }
 for(const [clock,row]of [["k-1","p"],["k-2","q"],["k-3","r"]])ck("complete SAME canonical retained "+row,norm(sig(main)).includes(norm("Canonical (orbit 196 ("+clock+")) "+row+" W")));
 ck("fourth predecessor at exact actual k-4",sig(main).includes("Canonical (orbit 196 (k-4)) s L"));
 ck("three no-growth widths proved before substitution",["hLPW","hLQW","hLRW"].every(n=>maintext.includes("have "+n))&&["hngP","hngQ","hngR"].every(n=>maintext.includes("[nextWidth,if_pos "+n+"]")));
 ck("all three full pointwise joins and no-growth ports returned",contains(main,["hnextP,hnextQ,hnextR,hjoinP,hjoinQ,hjoinR,hngP,hngQ,hngR"]));
 ck("all three complete row and two-sided carry tuples returned",contains(main,["hpreP,hloP,hhiP,hpreQ,hloQ,hhiQ,hpreR',hloR',hhiR"]));
 ck("both e branches use SAME actual R",contains(main,["actual196_one_five_eleven_nine_incoming (k-3) W r hcanR hW","actual196_one_five_eleven_six_incoming (k-3) W r hcanR hW","Or.inl ⟨he0","Or.inr ⟨he1"]));
 ck("selected R fourth9/6 and correlated fourth carry",contains(main,["[1,5,11,9-3*e]","[0,0,0,1,1-e]","selected_fourth e f he hf hfe hmin"]));
 ck("width8 contradiction applied to actual R",contains(main,["selected_middle_width (columnSum r W) W e hW8 he hlowR.2.2.2.2 hhighR.2.2.2.2"]));
 ck("isolated fourth-clock helpers consume SAME canonical S",contains(main,["canonical_clock_width_upper (k-4) L s hcanS","fourth_clock_thirteen k L hL8 hcap","fourth_clock_fifteen k L hL9 hcap"]));
 ck("clock shifts normalize Nat subtraction explicitly",(maintext.match(/simpa only \[Nat.sub_sub,Nat.reduceAdd\] using hcan/g)||[]).length===4);
 ck("full branch guards retain L8 and fourth6 width/clock strengthening",norm(sig(main)).includes("(L = 8 → c = t)")&&norm(sig(main)).includes("(e = 1 ∧ 9 ≤ L ∧ 10 ≤ W ∧ 15 ≤ k"));
 for(const [key,ev]of Object.entries(input.actual_git)){
  ck("actual immutable Git path "+key,ev.evidence.commit.sha===ev.ref&&ev.evidence.leaf.type==="blob"&&ev.evidence.chain.length>0);
 }
 const G=input.actual_git;
 for(const [key,rkey]of [["core_source","current:source"],["core_audit","current:audit"],["final_source","current:source"],["final_audit","current:audit"],["binding_api","current:api"],["final_api","current:api"],["final_binding","current:binding"],["supplier_source","supplier:source"],["supplier_audit","supplier:audit"],["supplier_genuine","supplier:genuine"]]){
  const l=G[key].evidence.leaf,r=R[rkey];
  ck("actual Git blob and size "+key,l.sha===r.hash.git_blob&&l.size===r.hash.bytes);
 }
 ck("actual binding core tree and parent exact",binding.source_core===input.source_commit&&binding.source_tree===G.core_source.evidence.commit.tree.sha&&same(binding.source_parents,G.core_source.evidence.commit.parents.map(p=>p.sha)));
 ck("source and audit remain exact at author final",G.final_source.ref===input.author_final&&G.final_audit.ref===input.author_final&&G.final_source.evidence.leaf.sha===G.core_source.evidence.leaf.sha&&G.final_audit.evidence.leaf.sha===G.core_audit.evidence.leaf.sha);
 const ar=JSON.parse(R["author:report"].content),receipt=JSON.parse(R["author:receipt"].content);
 ck("author evidence remains separately attributed",ar.source_core===input.source_commit&&ar.independent_review_claimed===false&&ar.native_acceptance===false);
 ck("author receipt binds fixed source/audit and pending native",receipt.source_core===input.source_commit&&receipt.native_acceptance===false&&pinEq(receipt.source,R["current:source"].hash)&&pinEq(receipt.audit,R["current:audit"].hash));
 return {schema:"p196-ten-four-twelve-eighteen-independent-source-checks-v1",status:C.every(c=>c.pass)?"PASS":"FAIL",checks_passed:C.filter(c=>c.pass).length,checks_failed:C.filter(c=>!c.pass).length,checks:C,full_types:x,declared_scope:{whole_declarations:x.declarations.length,private:45,public:3,new_private:26,literal_donors:19},limits:"Fresh source/API/provenance checks; no Lean invocation, scalar enumeration, prior suite replay or native acceptance."};
}

function checkReport(report,input,H,result){
 const C=[],ck=(name,pass)=>C.push({name,pass:!!pass}),R=Object.fromEntries(input.references.map(r=>[r.key,r]));
 const x=extract(R["current:source"].content,R["current:audit"].content,input.module);
 ck("standard independent source/API schema",report.schema==="p196-independent-source-api-review-v1");
 ck("exact source-only status and no blockers",report.status==="SOURCE_API_PASS_NATIVE_PENDING"&&report.native_acceptance===false&&report.checks_failed===0&&same(report.blockers,[]));
 ck("actual source snapshot and tree",report.reviewed_commit===input.source_commit&&report.source_core_tree===input.actual_git.core_source.evidence.commit.tree.sha);
 ck("module and full endpoint inventory",report.module===input.module&&same(report.endpoints,x.endpoints));
 for(const role of ["source","audit"]){
  const r=R["current:"+role],origin=role==="source"?input.source_commit:input.audit_commit;
  for(const alias of [role+"_commit",role+"_origin",role+"_origin_commit"])ck("strict commit-string "+alias,typeof report[alias]==="string"&&report[alias]===origin);
  ck("nested complete "+role+" origin/path/hash",report[role].commit===origin&&report[role].path===r.path&&pinEq(report[role],r.hash));
  ck("flat "+role+" path/hash aliases",report[role+"_origin_path"]===r.path&&report[role+"_path"]===r.path&&report[role+"_sha256"]===r.hash.sha256&&report[role+"_git_blob"]===r.hash.git_blob);
 }
 for(const k of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])ck("complete standard map "+k,same(report[k],x[k]));
 ck("raw expanded/source equality asserted and exact",same(x.raw_public_types,x.raw_expanded_types)&&report.full_expanded_audit_matches_public_type_byte_for_byte===true);
 ck("numeric3 imported/full aliases",Number.isInteger(report.explicit_imported_types)&&report.explicit_imported_types===3&&report.full_type_count===3&&report.full_endpoint_count===3);
 ck("exact UTF8 raw/trimmed type sizes",same(report.complete_raw_type_bytes,input.expected_raw_bytes)&&same(report.complete_trimmed_type_bytes,input.expected_trimmed_bytes));
 ck("all three full nine-caller imports",same(report.audit_callers,x.calls)&&same(Object.values(report.explicit_argument_counts),[9,9,9]));
 ck("source/audit axiom requests exact",same(report.source_axiom_commands,x.endpoints)&&same(report.audit_axiom_commands,x.endpoints));
 ck("strict representation qualifiers",report.source_review_representation==="standard-endpoint-maps-trimmed"&&report.explicit_imported_types_representation==="numeric-count");
 ck("whole48 /45private /3public and19literal scope",report.declaration_scope.whole_declarations===48&&report.declaration_scope.private===45&&report.declaration_scope.public===3&&report.declaration_scope.new_private===26&&report.literal_donor_custody.length===19);
 ck("fresh current assertion count exact",report.checks_passed===result.checks_passed&&result.checks_failed===0);
 ck("whole input count and bytes exact",report.complete_input_reference_count===input.references.length&&report.complete_input_reference_bytes===input.references.reduce((s,r)=>s+r.hash.bytes,0));
 ck("current binding and author final exact",report.source_binding_commit===input.binding_commit&&report.author_final===input.author_final);
 ck("author313 separately attributed without replay",report.author_checks_separately_attributed.checks_passed===313&&report.author_checks_separately_attributed.checks_failed===0&&report.author_checks_separately_attributed.replayed===false&&report.author_checks_separately_attributed.independent_credit===0);
 ck("current author and reviewer distinct",report.source_author==="Serotine134"&&report.reviewer_agent==="/root/v1_minimal_review"&&report.reviewer_participation.current_source_author===false&&report.independent_review===true);
 ck("upstream utility and imported supplier authorship disclosed",report.reviewer_participation.historical_task42_utility_parent_author===true&&report.reviewer_participation.imported_ten_four_ten_supplier_author===true&&report.reviewer_participation.current_scalar_contributor===false);
 ck("18 substantive whole-source findings",report.findings.length===18&&report.findings.every(f=>f.id&&f.subject&&f.finding));
 ck("reviewer-only representation corrections disclosed",report.reviewer_only_corrections.length===1&&report.reviewer_only_corrections[0].initial_checks_failed===2&&report.reviewer_only_corrections[0].candidate_change===false&&same(report.candidate_source_corrections,[]));
 ck("no compiler/kernel/observed axiom claim",report.lean_compiler_invoked===false&&report.lean_parse_verified===false&&report.kernel_verified===false&&report.observed_axioms===null);
 ck("P196 remains unresolved",report.p196_resolved===false);
 ck("accepted utility credit limited to donor",report.accepted_donor_qualification.native_acceptance_of_donor_only===true&&report.accepted_donor_qualification.accepted_proof_replays===0&&report.native_acceptance===false);
 ck("exact distinct supplier genuine reused without replay",report.reused_genuine.commit==="a8aafb863b92f46432cf1da826d54747847099d9"&&report.reused_genuine.replayed===false&&report.reused_genuine.native_acceptance===false&&report.reused_genuine.used_raw_type_bytes===211);
 ck("prior copied-helper review is not whole-donor approval",report.source_only_donor_qualification.includes("only three copied4efb helpers"));
 for(const[k,v]of Object.entries(report.operations))ck("zero forbidden/repeated operation "+k,v===0);
 return {schema:"p196-ten-four-twelve-eighteen-independent-report-contract-v1",status:C.every(c=>c.pass)?"PASS":"FAIL",checks_passed:C.filter(c=>c.pass).length,checks_failed:C.filter(c=>!c.pass).length,checks:C};
}
module.exports={run,checkReport,extract,same,pinEq};

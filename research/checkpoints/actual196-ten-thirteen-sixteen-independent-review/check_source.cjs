"use strict";
module.exports = function(I,H){
 const checks=[],c=(name,pass,detail)=>checks.push({name,pass:!!pass,...(!pass?{detail}: {})});
 const canon=v=>JSON.stringify((function s(x){return Array.isArray(x)?x.map(s):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,s(x[k])])):x;})(v));
 const eq=(a,b)=>canon(a)===canon(b),pins=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 const refs=new Map(I.refs.map(x=>[x.role,x])),t=n=>{if(!refs.has(n))throw Error("Missing whole input "+n);return refs.get(n).text;},j=n=>JSON.parse(t(n)),C=I.config;
 const S=t("core:sources/TenThirteenSixteenReturnFrontier.lean.txt"),A=t("core:sources/ImportedAudit.lean.txt"),API=j("binding:API_BINDINGS.json"),B=j("binding:ACTUAL_SOURCE_BINDING.json"),D=j("core:DONOR_BINDINGS.json"),DEP=j("core:DEPENDENCY_BINDINGS.json");
 c("unique complete input roles",refs.size===I.refs.length);
 for(const r of I.refs)c("complete ordinary input "+r.role,typeof r.text==="string"&&pins(H(r.text),r));
 for(const r of I.direct_origin_readbacks){const x=refs.get(r.role);c("actual immutable origin "+r.role,!!x&&x.commit===r.commit&&x.path===r.path&&pins(x,r));}
 c("actual current source commit/tree",I.source_commit_metadata.sha===C.source&&I.source_commit_metadata.tree.sha===B.source_tree);
 c("actual source parent",eq(I.source_commit_metadata.parents.map(x=>x.sha),["7ee28ac0e0328271c90b016fef52f0f913428267"]));
 c("actual completed author lineage",I.author_final_metadata.sha===C.final&&I.author_final_metadata.tree.sha===C.final_tree&&eq(I.author_final_metadata.parents.map(x=>x.sha),[C.author]));
 c("complete actual final subtree",I.final_subject_metadata.sha===C.subtree&&!I.final_subject_metadata.truncated);
 const leaves=new Map(I.final_subject_metadata.tree.map(x=>[x.path,x]));
 for(const [p,s]of [["sources/TenThirteenSixteenReturnFrontier.lean.txt",S],["sources/ImportedAudit.lean.txt",A]]){const x=leaves.get(p),h=H(s);c("current core body retained in final "+p,!!x&&x.sha===h.git_blob&&x.size===h.bytes&&x.mode==="100644"&&x.type==="blob");}
 const imports=s=>[...s.matchAll(/^import ([A-Za-z0-9_.]+)$/gm)].map(x=>x[1]);
 const wantedImports=["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction","P196.Actual196NongrowthAdjacency.ZeroArmHighSecondChainObstruction"];
 c("exact source import closure",eq(imports(S),wantedImports));c("exact current imported audit",eq(imports(A),[C.module]));
 c("namespace identity",S.includes("namespace "+C.module+"\n")&&S.includes("end "+C.module+"\n"));
 for(const x of ["set_option autoImplicit false","set_option Elab.async false"])c("source/audit option "+x,S.includes(x)&&A.includes(x));
 for(const x of [/\bsorry\b/,/\badmit\b/,/\bsorryAx\b/,/^\s*(?:private\s+)?axiom\b/m,/\bnative_decide\b/,/\bby_contra\b/,/\bnorm_num\b/,/\bunsafe\b/,/set_option\s+linter[^\n]*false/])c("no placeholder/escape/unavailable tactic "+x.source,!x.test(S)&&!x.test(A));
 const matches=s=>[...s.matchAll(/^(private )?(theorem|def) ([A-Za-z0-9_]+)\b/gm)];
 function decls(s){const m=matches(s),o=new Map();for(let i=0;i<m.length;i++)o.set(m[i][3],s.slice(m[i].index,i+1<m.length?m[i+1].index:s.length).split(/\n\/--/)[0].split(/\nend /)[0].trimEnd());return o;}
 function header(raw){let depth=0;for(let i=0;i<raw.length;i++){if("({[".includes(raw[i]))depth++;else if(")}]".includes(raw[i]))depth--;else if(raw[i]===":"&&depth===0)return raw.slice(0,i);}throw Error("No top-level type colon");}
 const ds=decls(S),ms=matches(S),pub=ms.filter(x=>!x[1]&&x[2]==="theorem"),examples=[...A.matchAll(/^example\b/gm)];
 const endpoints=pub.map(x=>C.module+"."+x[3]),wanted=["actual196_ten_thirteen_sixteen_return_frontier","actual196_ten_thirteen_sixteen_fourth_eq_nine"].map(x=>C.module+"."+x);
 c("thirty private plus two public declarations",ms.length===32&&ds.size===32&&ms.filter(x=>x[1]).length===30&&pub.length===2);
 c("exact ordered endpoints",eq(endpoints,wanted));c("two complete explicit audit examples",examples.length===2);
 const raw_public_types={},raw_expanded_types={},full_public_types={},full_expanded_types={},argument_order={},explicit_argument_counts={};
 for(let i=0;i<endpoints.length;i++){
  const n=endpoints[i],m=pub[i],p=m.index+m[0].length,q=S.indexOf(":=",p),raw=S.slice(p,q),a=examples[i].index+examples[i][0].length,z=A.indexOf(":=",a),expanded=A.slice(a,z),head=header(raw),args=[...head.matchAll(/\(([^():]+)\s*:/g)].flatMap(x=>x[1].trim().split(/\s+/));
  raw_public_types[n]=raw;raw_expanded_types[n]=expanded;full_public_types[n]=raw.trim();full_expanded_types[n]=expanded.trim();argument_order[n]=args;explicit_argument_counts[n]=args.length;
  c("full raw source/audit equality "+n,raw===expanded);c("exact raw byte count "+n,H(raw).bytes===[2436,211][i]);
  c("exact eight caller names "+n,eq(args,["k","W","d","hcanon","hW","h0","h1","h2"]));
  c("same canonical width-five premise "+n,head.includes("(hcanon : Canonical (orbit 196 k) d W)")&&head.includes("(hW : 5 ≤ W)"));
  c("generic first-three premise without fourth premise "+n,head.includes("(h2 : columnSum d W 2 = 16)")&&!head.includes("columnSum d W 3"));
  const tail=A.slice(z,i+1<examples.length?examples[i+1].index:A.indexOf("#print",z));c("explicit imported application "+n,tail.includes("exact "+n+" "+args.join(" ")));
 }
 const maps={full_public_types,full_expanded_types,raw_public_types,raw_expanded_types,argument_order,explicit_argument_counts};
 for(const [k,v]of Object.entries(maps)){c("complete current API "+k,eq(API[k],v));c("complete current binding "+k,eq(B[k],v));}
 for(const [label,x]of [["API",API],["binding",B]]){
  for(const k of ["reviewed_commit","source_origin","audit_origin","source_origin_commit","audit_origin_commit"])c(label+" strict origin string "+k,x[k]===C.source);
  for(const [role,s,path]of [["source",S,C.prefix+"/sources/TenThirteenSixteenReturnFrontier.lean.txt"],["audit",A,C.prefix+"/sources/ImportedAudit.lean.txt"]])c(label+" complete "+role+" identity",x[role].commit===C.source&&x[role].path===path&&pins(H(s),x[role]));
  c(label+" numeric imported2 and endpoint2",typeof x.explicit_imported_types==="number"&&x.explicit_imported_types===2&&x.full_endpoint_count===2);
 }
 const prints=endpoints.map(x=>"#print axioms "+x);
 c("both complete source print commands",eq(S.split("\n").filter(x=>x.startsWith("#print ")),prints));c("both complete audit print commands",eq(A.split("\n").filter(x=>x.startsWith("#print ")),prints));c("API print inventory",eq(API.source_axiom_commands,endpoints)&&eq(API.audit_axiom_commands,endpoints));
 const by=new Map(I.refs.filter(x=>x.commit&&x.path).map(x=>[x.commit+":"+x.path,x]));
 c("nineteen literal donor records",D.literal.length===19);
 for(const d of D.literal){const r=by.get(d.origin.commit+":"+d.origin.path),own=ds.get(d.name),old=r?decls(r.text).get(d.name):null;c("complete donor origin "+d.name,!!r&&pins(r,d.origin));c("literal donor full body "+d.name,typeof own==="string"&&own===old);c("donor declaration pin "+d.name,typeof own==="string"&&pins(H(own),d.declaration_pin));}
 c("one bounded adapted donor",D.adapted.length===1);
 const ad=D.adapted[0],ar=by.get(ad.source.commit+":"+ad.source.path),old=ar?decls(ar.text).get("five_six_sixteen_forces_nongrowing"):null,current=ds.get("five_six_eighteen_forces_nongrowing");
 c("complete adapted old authority",old===ad.old&&!!ar&&pins(ar,ad.source));c("complete adapted current body",current===ad.new);
 c("exact two-substitution adaptation",ad.old.replace("five_six_sixteen_forces_nongrowing","five_six_eighteen_forces_nongrowing").replace("(h2 : nextColumns p L 2 = 16)","(h2 : nextColumns p L 2 = 18)")===ad.new);
 c("exact complete adaptation inverse",ad.new.replace("five_six_eighteen_forces_nongrowing","five_six_sixteen_forces_nongrowing").replace("(h2 : nextColumns p L 2 = 18)","(h2 : nextColumns p L 2 = 16)")===ad.old);
 const scalar=[
 ["ng_zero_one_sixteen",["NgCell x 0 1 16 a b","x = 18 ∧ a = 1 ∧ b = 0","have ha01 : a = 0 ∨ a = 1","have hb01 : b = 0 ∨ b = 1"]],
 ["ng_high_zero_input_le_nine",["NgCell x lo 0 y a b","x ≤ 9"]],
 ["ng_zero_one_bounded_input_le_fourteen",["NgCell x 0 1 y a b","(hy : y ≤ 9)","x ≤ 14"]],
 ["ng_one_zero_actual_lower_selects_wrap",["NgCell x 1 0 y a b","(hx : 8 ≤ x)","(hy : y ≤ 14)","x = 9 ∧ a = 1 ∧ b = 0 ∧ y = 9","rcases ha01 with rfl | rfl"]],
 ["ng_zero_one_nine_input",["NgCell 9 0 1 y a b","y = 9 ∧ a = 0 ∧ b = 1"]],
 ["ng_one_zero_nine_input",["NgCell 9 1 0 y a b","y = 9 ∧ a = 1 ∧ b = 0"]]];
 for(const [name,ps]of scalar)for(const p of ps)c("new scalar "+name+" : "+p,ds.get(name)?.includes(p));
 c("both paired quotient constraints",ds.get("NgCell").includes("a = (x + lo) / 10 ∧ hi = (x + b) / 10 ∧"));
 c("complete paired emission",ds.get("NgCell").includes("y + 10 * (a + hi) = 2 * x + lo + b"));
 c("exact same reflected successor indices",ds.get("ng_cell").includes("L-1-i = L-(i+1)")&&ds.get("ng_cell").includes("(carry p (L-(i+1)))"));
 c("head10 growing contradiction retains low0 high1",["have hp0 : p 0 = 9","have hl1 : carry p 1 = 0","have hh1 : carry p (L-1) = 1"].every(x=>ds.get("ten_thirteen_forces_nongrowing").includes(x)));
 c("head2 growing delayed remainder cap2",ds.get("two_thirteen_forces_nongrowing").includes("(11+carry p (L-1))%10 ≤ 2"));
 c("head5 growing contradiction keeps same second/third cells",["five_six_second_scalar (p 1) a b","rw [h2,hs1.1,hl2] at he2","five_six_delayed_third_upper a b hab hbb"].every(x=>current.includes(x)));
 const prefixes=[
 ["incoming_ten_thirteen_sixteen_prefix",["p 0 = 5 ∧ p 1 = 6 ∧ p 2 = 18","carry p 1 = 0 ∧ carry p 2 = 0 ∧ carry p 3 = 1","carry p (L-1) = 0 ∧ carry p (L-2) = 1 ∧ carry p (L-3) = 0","ten_thirteen_forces_nongrowing","ng_zero_one_sixteen"]],
 ["incoming_five_six_eighteen_prefix",["p 0 = 2 ∧ p 1 = 13 ∧ p 2 = 8","carry p 1 = 0 ∧ carry p 2 = 1 ∧ carry p 3 = 0","carry p (L-1) = 1 ∧ carry p (L-2) = 0 ∧ carry p (L-3) = 1","five_six_eighteen_forces_nongrowing","ng_one_zero_eighteen"]],
 ["incoming_two_thirteen_eight_prefix",["p 0 = 1 ∧ p 1 = 6 ∧ p 2 = 14","carry p 1 = 0 ∧ carry p 2 = 0 ∧ carry p 3 = 1","carry p (L-1) = 0 ∧ carry p (L-2) = 1 ∧ carry p (L-3) = 0","two_thirteen_forces_nongrowing","ng_zero_one_eight"]]];
 for(const [name,ps]of prefixes){c("nongrowth and exact width "+name,ds.get(name).includes("carry p L = 0 ∧ nextWidth p L = L"));for(const p of ps)c("prefix/port binding "+name+" : "+p,ds.get(name).includes(p));}
 const main=ds.get("actual196_ten_thirteen_sixteen_return_frontier");
 const joins=[
 "actual_predecessor k W d hk hcanon hW","actual_predecessor (k-1) W p hkp hpcanon hW","actual_predecessor ((k-1)-1) W q hkq hqcanon hW",
 "have hLpW : Lp = W := hpwidth.symm.trans hpnext","have hLqW : Lq = W := hqwidth.symm.trans hqnext","have hLrW : Lr = W := hrwidth.symm.trans hrnext","subst Lp","subst Lq","subst Lr",
 "have hk := actual_positive_clock k W d hcanon hW","have hkp := actual_positive_clock (k-1) W p hpcanon hW","have hkq := actual_positive_clock ((k-1)-1) W q hqcanon hW",
 "hpa hfit3 hpng hpl3 hph3 (hpjoin 3 hfit3)","hqa hfit3 hqng hql3 hqh3 (hqjoin 3 hfit3)","hra hfit3 hrng hrl3 hrh3 (hrjoin 3 hfit3)",
 "ng_high_zero_input_le_nine _ _ _ _ _ hpcell","ng_zero_one_bounded_input_le_fourteen _ _ _ _ hqcell hp3upper","(((k-1)-1)-1) W r hrcanon hW hr0 hr1 hr2",
 "ng_one_zero_actual_lower_selects_wrap _ _ _ _ hrcell hr3lower hq3upper","simpa only [hq3] using hqcell","simpa only [hp3] using hpcell",
 "hpjoin,hqjoin,hrjoin,hpng,hqng,hrng","Nat.lt_trans hkqlt (Nat.lt_trans hkplt hklt)"];
 for(const x of joins)c("SAME-history proof binding "+x,main.includes(x));
 c("standalone positive-clock subtraction",ds.get("preceding_clock_lt").includes("(k : Nat) (hk : 0 < k) : k-1 < k := by\n  omega"));
 c("all used columns fit width-five premise",["0","1","2","3"].every(i=>main.includes("have hfit"+i+" : "+i+" < W")));
 const raw=raw_public_types[endpoints[0]];
 for(const x of ["p","q","r"]){c("full same-width admissibility "+x,raw.includes("Admissible W (columnSum "+x+" W)"));c("full same-width transition "+x,raw.includes("nextWidth (columnSum "+x+" W) W = W"));c("full nongrowing source carry "+x,raw.includes("carry (columnSum "+x+" W) W = 0"));}
 c("three complete canonical clocks",raw.includes("Canonical (orbit 196 (k-1)) p W")&&raw.includes("Canonical (orbit 196 ((k-1)-1)) q W")&&raw.includes("Canonical (orbit 196 (((k-1)-1)-1)) r W"));
 c("all three complete column joins",(raw.match(/\(∀ i : Nat, i < W →/g)||[]).length===3);
 c("strict public return clock",raw.includes("((k-1)-1)-1 < k ∧"));
 c("nine exact public row/carry vectors",eq([...raw.matchAll(/=\s*(\[[0-9,]+\])/g)].map(x=>x[1]),["[5,6,18,9]","[0,0,0,1,1]","[0,0,1,0,0]","[2,13,8,9]","[0,0,1,0,0]","[0,1,0,1,1]","[1,6,14,9]","[0,0,0,1,1]","[0,0,1,0,0]"]));
 c("projection endpoint uses only full result",ds.get("actual196_ten_thirteen_sixteen_fourth_eq_nine").includes("(actual196_ten_thirteen_sixteen_return_frontier\n    k W d hcanon hW h0 h1 h2).1"));
 const bs=t("bound_source"),bg=j("bound_genuine"),bn=DEP.research_import.consumed_endpoint,bare=bn.split(".").pop(),bm=[...bs.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)].find(m=>m[1]===bare),br=bs.slice(bm.index+bm[0].length,bs.indexOf(":=",bm.index+bm[0].length));
 c("complete consumed lower-bound type",br===DEP.research_import.complete_type);
 c("exact eight lower-bound callers",eq(DEP.research_import.callers,["k","W","d","hcanon","hW","h0","h1","h2"]));
 c("lower-bound genuine source identity",bg.reviewed_commit===DEP.research_import.source_origin&&pins(bg.source,DEP.research_import.source)&&bg.source.path===DEP.research_import.source.path);
 c("lower-bound genuine audit identity",pins(bg.audit,DEP.research_import.audit)&&bg.audit.path===DEP.research_import.audit.path);
 c("lower-bound genuine complete consumed raw/trimmed maps",bg.raw_public_types[bn]===br&&bg.full_public_types[bn]===br.trim());
 c("lower-bound genuine/native-pending boundary",bg.status==="SOURCE_API_PASS_NATIVE_PENDING"&&bg.checks_failed===0&&bg.native_acceptance===false&&DEP.research_import.native_acceptance===false);
 c("Task40 not imported or called",!imports(S).some(x=>x.endsWith("OneSixFourteenNineReturnFrontier"))&&!S.includes("OneSixFourteenNineReturnFrontier.")&&DEP.not_imported_destination.qualification.includes("documented only; no Task40 theorem is imported or used."));
 for(const symbol of ["folded_carry_transition","next_column_no_overflow","next_column_overflow_outer","folded_delay_update","folded_emission_overflow","representation_next","value_injective","canonical_exists","orbit_positive","decimalLength_of_canonical"])c("complete Foundation provides "+symbol,t("foundation").includes(symbol));
 c("complete Foundation provides exact196 width theorem",t("foundation").includes("numeric196_width_bounds"));
 const arpt=j("current_author_report"),status=j("core:SOURCE_STATUS.json");
 c("author119+35 separately attributed",arpt.source_checks===119&&arpt.input_checks===35&&arpt.independent_review===false&&arpt.native_acceptance===false);
 c("uncompleted consultation receives no credit",arpt.consultations.some(x=>x.agent==="Native117"&&x.scope.includes("no reply")));
 c("no author census or Lean acceptance",status.native_acceptance===false&&status.lean_compilation_performed===false&&status.new_scalar_census_executions===0);
 c("literal/adapted/new scalar inventory",status.literal_utility_count===19&&status.adapted_utility_count===1&&status.new_private_scalar_count===6);
 return {schema:"p196-ten-thirteen-sixteen-independent-source-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,extracted:{endpoints,...maps,source_axiom_commands:prints,audit_axiom_commands:prints},qualification:"Fresh source/API/donor/clock and SAME-history structural checks accompanying the independent mathematical findings. No author suite, scalar census, Lean, native checker, actual/synthetic transcript parser, archive, original or opaque-body operation."};
};

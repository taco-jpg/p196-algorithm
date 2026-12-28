function declarations(s){
 const matches=[...s.matchAll(/^(private )?(theorem|def) ([A-Za-z0-9_]+)/gm)],result={};
 for(let i=0;i<matches.length;i++){const m=matches[i];let body=s.slice(m.index,i+1<matches.length?matches[i+1].index:undefined);const end=body.search(/\n(?:end |#print axioms )/);if(end>=0)body=body.slice(0,end);const doc=body.lastIndexOf("\n/--");if(doc>=0)body=body.slice(0,doc);result[m[3]]={name:m[3],private:!!m[1],kind:m[2],body:body.trimEnd()};}
 return result;
}
function rawType(d){const p=d.body.indexOf(":= by");if(p<0)throw Error("No theorem proof "+d.name);return d.body.slice(d.body.indexOf(d.name)+d.name.length,p);}
function explicitArgs(t){let i=0;const out=[];while(i<t.length){while(i<t.length&&/\s/.test(t[i]))i++;if(t[i]===":")break;if(t[i]!=="(")throw Error("Unexpected binder");let j=i+1,n=1;while(j<t.length&&n){if(t[j]==="(")n++;if(t[j]===")")n--;j++;}const b=t.slice(i+1,j-1);out.push(...b.slice(0,b.indexOf(":")).trim().split(/\s+/));i=j;}return out;}
function auditExamples(s){const ms=[...s.matchAll(/^example(?=\s)/gm)];return ms.map((m,i)=>{let x=s.slice(m.index,i+1<ms.length?ms[i+1].index:undefined);x=x.split("\n#print ")[0];const p=x.indexOf(":= by");return{raw:x.slice(7,p),call:x.slice(p+5).trim().replace(/^exact\s+/,"")};});}

function checkReview(I,H){
 const groups={common:[],parent:[],bound:[],selector:[]};
 const check=(g,n,v)=>groups[g].push({name:n,pass:!!v});
 const eq=(g,n,a,b)=>check(g,n,a===b);
 const json=k=>JSON.parse(I.bodies[k]);
 const pinEq=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 for(const [k,r] of Object.entries(I.references))check("common","whole input "+k,pinEq(H(I.bodies[k]),r));
 eq("common","whole reference count",Object.keys(I.references).length,I.whole_reference_count);
 eq("common","whole reference bytes",Object.values(I.references).reduce((a,x)=>a+x.bytes,0),I.whole_reference_bytes);
 const decls={},raws={};
 const expRaw={parent:[1030,1006,1189,2750],bound:[177,194,189,180,232],selector:[2780]};
 const expArgs={parent:[11,11,11,11],bound:[7,8,7,7,11],selector:[11]};
 const expDecl={parent:31,bound:21,selector:1};
 const printNames=(s,ns)=>[...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1].includes(".")?m[1]:ns+"."+m[1]);
 for(const g of I.module_keys){
   const M=I.modules[g],s=I.bodies[g+"-source"],a=I.bodies[g+"-audit"],D=declarations(s),A=auditExamples(a),pub=Object.values(D).filter(x=>!x.private);
   decls[g]=D;raws[g]={};
   eq(g,"module declaration inventory",Object.keys(D).length,expDecl[g]);
   eq(g,"public endpoint count",pub.length,M.endpoints.length);
   eq(g,"audit full-example count",A.length,M.endpoints.length);
   eq(g,"numeric imported type count",M.explicit_imported_types,M.endpoints.length);
   eq(g,"module namespace",M.module,s.match(/^namespace (.+)$/m)[1]);
   check(g,"complete source pin",pinEq(H(s),M.source));
   check(g,"complete audit pin",pinEq(H(a),M.audit));
   eq(g,"source string origin",M.source_origin,I.source_commits[g]);
   eq(g,"audit string origin",M.audit_origin,I.source_commits[g]);
   const imports=[...s.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
   eq(g,"all exact imports",JSON.stringify(imports),JSON.stringify(M.imports||M.lean_imports));
   for(const opt of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"]){
     check(g,"source option "+opt,s.includes("set_option "+opt));
     check(g,"audit option "+opt,a.includes("set_option "+opt));
   }
   check(g,"no unchecked proof/tactic escape",!/^\s*(?:axiom|unsafe)\b|\b(?:sorry|admit|native_decide|by_contra)\b/m.test(s));
   eq(g,"resolved source axiom commands",JSON.stringify(printNames(s,M.module)),JSON.stringify(M.endpoints));
   eq(g,"resolved audit axiom commands",JSON.stringify(printNames(a,M.module)),JSON.stringify(M.endpoints));
   for(let i=0;i<pub.length;i++){
     const d=pub[i],e=M.module+"."+d.name,t=rawType(d),args=explicitArgs(t);raws[g][d.name]=t;
     eq(g,e+" endpoint order",M.endpoints[i],e);
     eq(g,e+" full raw public",M.raw_public_types[e],t);
     eq(g,e+" full raw expanded",M.raw_expanded_types[e],A[i].raw);
     eq(g,e+" byte-identical audit type",A[i].raw,t);
     eq(g,e+" trimmed public",M.full_public_types[e],t.trim());
     eq(g,e+" trimmed expanded",M.full_expanded_types[e],A[i].raw.trim());
     eq(g,e+" raw bytes",H(t).bytes,expRaw[g][i]);
     eq(g,e+" explicit arity",args.length,expArgs[g][i]);
     eq(g,e+" stored arity",M.explicit_argument_counts[e],args.length);
     eq(g,e+" argument order",JSON.stringify(M.argument_order[e]),JSON.stringify(args));
     eq(g,e+" full exact caller",A[i].call,e+" "+args.join(" "));
   }
   const coreDir=json(g==="parent"?"parent-core-directory":"current-core-directory");
   const st=json(g==="parent"?"parent-sources":"current-sources");
   eq(g,"actual immutable source subtree",coreDir.find(x=>x.name==="sources").sha,st.sha);
   for(const [tag,p] of [["source",M.source],["audit",M.audit]]){
     const leaf=st.tree.find(x=>x.path===p.path.split("/").pop());
     eq(g,"actual "+tag+" leaf blob",leaf.sha,p.git_blob);
     eq(g,"actual "+tag+" leaf bytes",leaf.size,p.bytes);
   }
 }
 const P=decls.parent,B=decls.bound,S=decls.selector;
 const parentApi=I.modules.parent,donors=json("donors");
 const DD={
   "58fd806f835f9359dfc09bd2a943ac3106336046":declarations(I.bodies.utility_donor),
   "a4f09476a9f76f606b7750b5ff665245da360efa":declarations(I.bodies.current_scalar_donor),
   "0652f30e8c82db6f1fa966b5fb78d9810fdc2d3a":declarations(I.bodies.nine_fourteen_donor)
 };
 eq("parent","sixteen complete literal donors",parentApi.literal_copied_declarations.length,16);
 for(const d of parentApi.literal_copied_declarations){
   eq("parent","whole literal donor "+d.name,P[d.name].body,DD[d.commit][d.name].body);
   check("parent","donor declaration pin "+d.name,pinEq(H(P[d.name].body),d));
 }
 const repaired=declarations(I.bodies["current42-repaired"]);
 for(const n of ["ng_zero_one_one","one_five_second_scalar"])eq("parent","Task42 measured changes do not alter copied "+n,P[n].body,repaired[n].body);
 const D26=declarations(I.bodies["donor/task26"]),D44=declarations(I.bodies["donor/task44"]);
 eq("bound","fifteen complete literal donors",donors.declarations.length,15);
 for(const d of donors.declarations){
   const donor=d.source_commit==="a4f09476a9f76f606b7750b5ff665245da360efa"?D26:D44;
   eq("bound","whole literal donor "+d.name,B[d.name].body,donor[d.name].body);
   check("bound","donor declaration pin "+d.name,pinEq(H(B[d.name].body),d.declaration_pin));
 }
 const accepted=json("accepted-result"),acc=accepted.accepted.find(x=>x.module==="P196.Actual196NongrowthAdjacency.FiveTwoNineReturnFrontier");
 eq("bound","accepted Task26 complete source identity",acc.source_sha256,H(I.bodies["donor/task26"]).sha256);
 check("bound","saved formal partial acceptance",accepted.partial_acceptance_verified===true&&accepted.transcript_valid===true);
 const G44=json("donor/task44_genuine");
 eq("bound","Task44 genuine pending native",G44.status,"SOURCE_API_PASS_NATIVE_PENDING");
 eq("bound","Task44 genuine exact source",G44.source.sha256,H(I.bodies["donor/task44"]).sha256);

 const has=(g,n,d,parts)=>parts.forEach((p,i)=>check(g,n+" "+(i+1),d.body.includes(p)));
 has("parent","five-one growth exclusion",P.five_one_forces_nongrowing,["by_cases hng","change p 0 = 14","let a := carry p (L-1)","rcases haCases with ha0 | ha1","rw [ha0] at he1","rw [ha1] at he1"]);
 has("parent","first NG profile",P.nongrowing_five_one_two_nine_plus_five_profile,["ng_zero_zero (p 0) 5","ng_zero_one_one (p 1)","ng_one_one_two (p 2)","ng_one_one_nine_plus_five (p 3) e","(L = 8 → e = 1)","[0,0,1,1,1]","[0,1,1,1,e]","hc4.symm.trans hl4"]);
 has("parent","positive wrap equation retained",P.ng_one_one_two,["NgCell x 1 1 2 l h","have hl1 : l = 1","rw [hl1] at he"]);
 has("parent","both first fourth choices",P.ng_one_one_nine_plus_five,["e = 0 ∨ e = 1","ng_one_one_nine x l h hn","ng_one_one_fourteen x l h hn"]);
 has("parent","growing second scalar",P.growing_two_ten_second_scalar,["a = (x+b)/10","10 = (x+1)%10+(11+a)%10","x = 8+9*a","rcases haCases with rfl | rfl"]);
 has("parent","growing third scalar",P.growing_two_ten_ten_third_scalar,["b = (x+c)/10","10 = (x+a)%10+(8+9*a+b)%10","x = 2+9*b","rcases haCases","rcases hbCases"]);
 has("parent","large fourth rejects growth",P.two_ten_ten_large_fourth_forces_nongrowing,["h3 : nextColumns p L 3 = 14+2*e","have hp1 := growing_two_ten_second_scalar","have hp2 := growing_two_ten_ten_third_scalar","Nat.mod_lt (p 3+b)","(2+9*b+c)%10 ≤ 3","rcases hbCases with hb0 | hb1"]);
 has("parent","second NG zero carry profile",P.nongrowing_two_ten_ten_fourteen_plus_two_profile,["p 0 = 1 ∧ p 1 = 5 ∧ p 2 = 5 ∧ p 3 = 7+e","ng_zero_zero (p 3) (14+2*e)","[0,0,0,0,0]"]);
 has("parent","terminal third bit scalar",P.growing_one_five_five_third_scalar,["b = (x+c)/10","5 = (x+a)%10+(4+9*a+b)%10","x = 1+9*b","rcases haCases","rcases hbCases"]);
 has("parent","terminal fourth e retained",P.growing_one_five_five_seven_plus_fourth_scalar,["(_he : e ≤ 1)","c = (x+t)/10","7+e = (x+b)%10+(1+9*b+c)%10","x = 6+e+9*c","rcases hbCases","rcases hcCases"]);
 const profile=P.growing_one_five_five_seven_plus_profile;
 has("parent","three SAME scalar port applications",profile,["one_five_second_scalar (p 1) a b","(p 2) a b c hx2 hab hbb hcb hback2 he2","(p 3) e b c t hx3 he hbb hcb htb hback3 he3"]);
 has("parent","terminal reflection widths",profile,["have hnot4 : L ≠ 4","have hnot5 : L ≠ 5","have hnot6 : L ≠ 6","ha.2.2.2.1 0","ha.2.2.2.1 1","ha.2.2.2.1 2"]);
 has("parent","terminal width-seven/eight overlaps",profile,["L = 7 → c = e ∧ t = b","ha.2.2.2.2 3","rw [hp3] at hcentral","hc3.symm.trans hl3","L = 8 → c = t","hl4.symm.trans hc4"]);
 for(const name of ["actual196_five_one_two_nine_plus_five_incoming","actual196_two_ten_ten_fourteen_plus_two_incoming","actual196_one_five_five_seven_plus_incoming"]){
   has("parent","actual lift "+name,P[name],["actual_positive_clock k W d hcanon hW","actual_predecessor k W d hk hcanon hW","(hjoin 0 (by omega)).trans h0","(hjoin 3 (by omega)).trans h3"]);
 }
 const full=P.actual196_five_one_two_three_step_return_frontier;
 has("parent","three exact successive callers",full,["k W e d hcanon hW he h0 h1 h2 h3","(k-1) W e p hcanP hW he hp0 hp1 hp2 hp3","((k-1)-1) W e q hcanQ hW he hq0 hq1 hq2 hq3"]);
 has("parent","complete full-history payload",full,["Canonical (orbit 196 (k-1)) p W","Canonical (orbit 196 ((k-1)-1)) q W","Canonical (orbit 196 (((k-1)-1)-1)) r L","(W = 8 → e = 1)","L+1 = W ∧ 7 ≤ L","[2,10,10,14+2*e]","[1,5,5,7+e]","[10,4+9*a,1+9*b,6+e+9*c]"]);
 eq("parent","all three whole joins in full type",(rawType(full).match(/∀ i : Nat/g)||[]).length,3);
 check("parent","no terminal selector smuggled into parent",!rawType(full).includes("a = 0 → b = 1"));
 has("bound","zero-output cell all ports retained",B.ng_one_zero_zero_impossible,["NgCell x 1 0 0 a b","haCases : a = 0 ∨ a = 1","rcases haCases with rfl | rfl"]);
 has("bound","physical [5,2,0] exact chain",B.no_admissible_into_five_two_zero,["five_two_forces_nongrowing p L ha hL h0 h1","ng_cell p L 0 0 0 5","ng_cell p L 1 0 1 2","ng_cell p L 2 1 0 0","ng_one_zero_zero_impossible"]);
 has("bound","actual lift uses same predecessor",B.actual196_five_two_zero_impossible,["actual_predecessor k W d hk hcanon hW","no_admissible_into_five_two_zero (columnSum p L) L ha hL","(hjoin 2 (by omega)).trans h2"]);
 has("bound","growing [10,4] third lower bound",B.admissible_ten_four_growing_third_ge_four,["have hp0 : p 0 = 9","have hl1 : carry p 1 = 0","have hh1 : carry p (L-1) = 1","growing_ten_four_second_scalar","4 ≤ (14+carry p (L-2))%10","growing_emission p L 2"]);
 has("bound","both width branches retained",B.actual196_ten_four_third_ge_two,["by_cases hng : carry (columnSum p L) L = 0","have hLW : L = W","ng_cell (columnSum p L) L 2 0 0","have hp2zero : columnSum p L 2 = 0","actual196_five_two_zero_impossible (k-1) L p hcanP (by omega)","admissible_ten_four_growing_third_ge_four","rw [hjoin 2 (by omega)] at hge"]);
 has("bound","family guard exact current row",B.actual196_ten_four_family_selector,["(hb : b ≤ 1)","intro ha0","actual196_ten_four_third_ge_two k W d hcanon hW h0 h1'"]);
 const ext=json("type-extension"),before=rawType(full),sel=S.actual196_five_one_two_three_step_return_selection,after=rawType(sel);
 eq("selector","whole parent raw",ext.complete_parent_raw,before);
 eq("selector","whole current raw",ext.complete_current_raw,after);
 eq("selector","one exact conclusion frame",ext.frames.length,1);
 const f=ext.frames[0],fb=f.before,fa=f.after;
 eq("selector","frame before occurs once",before.split(fb).length-1,1);
 eq("selector","frame after occurs once",after.split(fa).length-1,1);
 eq("selector","whole forward type",before.replace(fb,fa),after);
 eq("selector","whole inverse type",after.replace(fa,fb),before);
 eq("selector","thirty-byte addition",H(after).bytes-H(before).bytes,30);
 has("selector","same oldest row caller",sel,["TenFourThirdLowerBound.actual196_ten_four_family_selector","(((k-1)-1)-1) L a b r hcanR (by omega) hbb hr0 hr1 hr2"]);
 has("selector","all same witnesses rebuilt",sel,["hW8,p,q,r,L,a,b,c,t","hcanP,hcanQ,hcanR,haP,haQ,haR,hLW,hL7,hab,hbb,hcb,htb,h7,h8","hrowP,hloP,hhiP,hrowQ,hloQ,hhiQ,hrowR,hloR,hhiR,hselect"]);
 check("selector","only guarded low-second conclusion",after.endsWith("(a = 0 → b = 1) "));
 check("selector","original e remains external",(after.match(/\(k W e : Nat\)/g)||[]).length===1);
 check("selector","high-second arm not globally fixed",!after.includes("∧ a = 0")&&!after.includes("∧ b = 1"));
 eq("selector","all three full joins retained",(after.match(/∀ i : Nat/g)||[]).length,3);

 const cm=json("core-meta"),pm=json("parent-core-meta"),fm=json("final-meta"),pf=json("parent-final-meta"),am=json("author-meta");
 eq("common","actual new core identity",cm.sha,I.source_commits.bound);
 eq("common","actual parent core identity",pm.sha,I.source_commits.parent);
 eq("common","new core sole prerequisite final",JSON.stringify(cm.parents.map(p=>p.sha)),JSON.stringify([I.author_finals.parent]));
 eq("common","actual current author source parent",JSON.stringify(am.parents.map(p=>p.sha)),JSON.stringify([I.source_commits.bound]));
 eq("common","actual new final author parent",JSON.stringify(fm.parents.map(p=>p.sha)),JSON.stringify([am.sha]));
 eq("common","actual current final identity",fm.sha,I.author_finals.bound);
 eq("common","actual parent final identity",pf.sha,I.author_finals.parent);
 eq("common","selector same current immutable source",I.source_commits.selector,I.source_commits.bound);
 eq("parent","Foundation and Prefix only",JSON.stringify(parentApi.lean_imports),JSON.stringify(["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]));
 eq("bound","Foundation and Prefix only",JSON.stringify(I.modules.bound.imports),JSON.stringify(parentApi.lean_imports));
 eq("selector","only whole-reviewed parent and bound imports",JSON.stringify(I.modules.selector.imports),JSON.stringify([I.modules.parent.module,I.modules.bound.module]));
 check("parent","Foundation canonical digit uniqueness interface retained",I.bodies.foundation.includes("theorem value_injective"));
 check("parent","Foundation canonical width interface retained",I.bodies.foundation.includes("theorem decimalLength_of_canonical"));
 check("parent","Prefix zero-overflow bound present",I.bodies.prefix.includes("no_overflow_outer_ge_two"));
 for(const g of I.module_keys){
  if(g==="parent")eq(g,"current source pending native",I.modules[g].native_acceptance,false);
  else eq(g,"current packet source-only status",json("current-api").status,"SOURCE_ONLY_UNCOMPILED");
  eq(g,"public raw/expanded map exact keys",JSON.stringify(Object.keys(I.modules[g].raw_public_types)),JSON.stringify(Object.keys(I.modules[g].raw_expanded_types)));
  eq(g,"full public/expanded map exact keys",JSON.stringify(Object.keys(I.modules[g].full_public_types)),JSON.stringify(Object.keys(I.modules[g].full_expanded_types)));
 }
 for(const k of ["author_checker_executions","scalar_census_executions","native_executions","original_requests","parser_invocations","archive_requests","opaque_body_reads","ref_mutations","workflow_mutations"])eq("common","review boundary "+k,I[k],0);
 const results=Object.fromEntries(Object.entries(groups).map(([k,checks])=>[k,{checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,failures:checks.filter(x=>!x.pass).map(x=>x.name)}]));
 const all=Object.values(groups).flat();
 return{schema:"p196-ten-four-third-five-one-two-independent-checks-v1",results,checks_passed:all.filter(x=>x.pass).length,checks_failed:all.filter(x=>!x.pass).length,failures:all.filter(x=>!x.pass).map(x=>x.name),author_suite_executed:false,scalar_census_executed:false,native_executions:0,original_requests:0,parser_invocations:0};
}

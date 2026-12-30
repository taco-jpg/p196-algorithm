function checkEarlierHeadSource(I,H,R,expand){
 const out=[];const eq=(name,a,b)=>out.push({name,pass:JSON.stringify(a)===JSON.stringify(b)});const ok=(name,v)=>out.push({name,pass:!!v});
 for(const [name,r]of Object.entries(I.origins))eq("whole origin "+name,H.fingerprint(r.body),r.pin);
 const source=I.source,audit=I.audit,ps=expand(R.strip(source)),pa=expand(R.strip(audit)),pp=expand(R.strip(I.parent));
 const defs={Canonical:R.defFrom(I.foundation,"Canonical")};const norm=a=>R.normalizer(defs)(a);
 const names=[["actual_eleven_seven_seven_two_impossible",6],["actual_five_nine_eight_same_earlier_head_restriction",10]];
 for(const [n,arity]of names){const d=R.declaration(ps,n),l=R.declaration(pa,n+"_literal");eq("source arity "+n,d.groups.length,arity);eq("audit arity "+n,l.groups.length,arity);
  for(let k=0;k<arity;k++){eq("binder "+n+" "+k,d.groups[k].name,l.groups[k].name);eq("full input "+n+" "+k,norm(d.groups[k].ast),norm(l.groups[k].ast));}
  eq("full result "+n,norm(d.resultAst),norm(l.resultAst));
 }
 const current=R.declaration(ps,names[1][0]),parent=R.declaration(pp,"actual_five_nine_eight_same_two_step_predecessors");
 for(let k=0;k<10;k++){eq("unchanged original598 input name "+k,current.groups[k].name,parent.groups[k].name);eq("unchanged original598 input type "+k,norm(current.groups[k].ast),norm(parent.groups[k].ast));}
 const extra=R.parse("columnSum f (L-1) 2=16 ∨ columnSum f (L-1) 3=11");
 let removed=0;
 function project(a){if(!Array.isArray(a))return a;if(a[0]==="op"&&a[1]==="∧"&&JSON.stringify(a[3])===JSON.stringify(extra)){removed++;return a[2];}return a.map(v=>Array.isArray(v)?project(v):v);}
 const projected=project(current.resultAst);eq("exactly one appended SAME-f clause",removed,1);eq("entire parent result after exact projection",norm(projected),norm(parent.resultAst));
 const clean=R.strip(source);
 eq("sole parent import",clean.match(/^import .+$/gm),["import Actual196FiveNineEightTwoStepPredecessorCore"]);
 eq("source query inventory",clean.match(/^#(?:check|print axioms) .+$/gm),names.flatMap(([n])=>["#check "+n,"#print axioms "+n]));
 eq("full audit query inventory",R.strip(audit).match(/^#(?:check|print axioms) .+$/gm),names.flatMap(([n])=>["#check "+n+"_literal","#print axioms "+n+"_literal"]));
 ok("no proof holes or trust shortcuts",!/\b(?:sorry|admit|unsafe|native_decide|axiom)\b/.test(clean));
 ok("explicit namespaces",clean.includes("open DecimalDigits FoldedDecimal Lychrel196 NormalizationBridge"));
 ok("no linter weakening",!/\bset_option\s+linter\./.test(clean));
 eq("existing parent supplier invoked once",(clean.match(/\bactual_five_nine_eight_same_two_step_predecessors\b/g)||[]).length,1);
 ok("SAME e and f fields reconstructed",clean.includes("exact ⟨timeBound,bitSum,e,f,canE,flatE,mapE,relation,\n    canF,growF,mapF,options,headF,refined⟩"));
 ok("first actual predecessor positivity derived",clean.includes("actual_width_four_positive t L d (by omega) hd"));
 ok("second actual predecessor positivity derived",clean.includes("actual_width_four_positive (t-1) L e (by omega) canE"));
 ok("same actual predecessor calls",clean.includes("previous_columns t L d positive hd")&&clean.includes("previous_columns (t-1) L e previousPositive canE"));
 ok("head eleven forces nongrowth through existing API",clean.includes("forward_head_gt_ten_nongrowing q K admissible")&&clean.includes("imageHead.symm ▸ (by decide : (10:Nat)<11)"));
 ok("actual earlier prefix room derived",clean.includes("have widthBound : L≤J+1")&&clean.includes("have sourceRoom : 4≤J := by omega"));
 ok("exact flat predecessor table",clean.includes("noOverflowPred [11,7,7,2] 0 0=[[5,13,13,0]] := by decide"));
 ok("exact empty inverse set",clean.includes("prefixPredecessors [5,13,13,0]=[] := by decide"));
 ok("same actual f used in exclusion",clean.includes("(t-2) (L-1) f (by omega) canF bad"));
 ok("both original parameter arms retained",clean.includes("rcases options with ⟨_zero,prefixE⟩ | ⟨_one,_zZero,prefixE⟩"));
 ok("growing width uses original same mapF",clean.includes("(image_four q (L-1) L e (by omega) mapF).trans firstFour"));
 ok("only four Lean declarations",Array.from(clean.matchAll(/^(?:private )?(?:theorem|def) /gm)).length===4);
 return{checks:out,total:out.length,passed:out.filter(x=>x.pass).length,failures:out.filter(x=>!x.pass),native:0,old_source_suites:0};
}
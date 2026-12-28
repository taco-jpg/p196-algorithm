function checkSource(I,H){
 const B=I.bodies;
 const rows=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),check=(id,p)=>rows.push({id,passed:!!p}),count=(s,t)=>s.split(t).length-1;
 function pin(id,s,p){const q=H(s);for(const k of ["bytes","sha256","git_blob"])check(id+"/"+k,q[k]===p[k]);}
 function decl(s,n){const m=new RegExp("^(?:private )?(?:theorem|def) "+n+"(?=\\s|\\()","m").exec(s);if(!m)throw Error(n);const t=s.slice(m.index),e=/\n(?:(?:private )?(?:theorem|def) |end |#print axioms )/.exec(t);let d=e?t.slice(0,e.index):t;const x=d.lastIndexOf("\n/--");if(x>=0)d=d.slice(0,x);return d.trimEnd();}
 function raw(s,n){const d=decl(s,n);return d.slice(d.indexOf(n)+n.length,d.indexOf(":= by"));}
 function args(t){let i=0;const out=[];while(i<t.length){while(i<t.length&&/\s/.test(t[i]))i++;if(t[i]===":")break;if(t[i]!=="(")throw Error("Explicit binder");let j=i+1,d=1;while(j<t.length&&d){if(t[j]==="(")d++;if(t[j]===")")d--;j++;}const b=t.slice(i+1,j-1);out.push(...b.slice(0,b.indexOf(":")).trim().split(/\s+/));i=j;}return out;}
 function examples(s){return [...s.matchAll(/^example(?=\s)/gm)].map((m,i,a)=>{let d=s.slice(m.index,i+1<a.length?a[i+1].index:undefined);d=d.split("\n#print ")[0];const p=d.indexOf(":= by");return {type:d.slice(7,p),call:d.slice(p+5).trim().replace(/^exact\s+/,"").split(/\s+/)};});}

 for(const [k,r] of Object.entries(I.references)){
   check("complete-input/"+k,typeof B[k]==="string");
   pin("input-pin/"+k,B[k],r);
   check("locator/"+k,k==="foundation"?
     r.kind==="ordinary_git_blob"&&r.url.endsWith("/"+r.git_blob):
     /^[0-9a-f]{40}$/.test(r.commit)&&typeof r.path==="string"&&r.path.length>0);
 }
 check("actual-core",I.actual_commit.sha===I.source_commit);
 check("actual-tree",I.actual_commit.tree.sha===I.source_tree);
 check("sole-parent",I.actual_commit.parents.length===1&&I.actual_commit.parents[0].sha===I.parent_commit);
 check("eight-additions",I.actual_delta.length===8&&I.actual_delta.every(x=>x.status==="added"&&x.path.startsWith(I.prefix+"/")));
 check("eight-whole-readbacks",I.whole_readbacks.length===8&&I.whole_readbacks.every(x=>x.whole_read));
 const s=B.source,a=B.audit,api=JSON.parse(B.api_bindings),dep=JSON.parse(B.donor_bindings),
   obligations=JSON.parse(B.research_obligations),status=JSON.parse(B.status),
   frames=JSON.parse(B.construction_frames);
 for(const r of I.whole_readbacks){const k=Object.keys(I.references).find(k=>I.references[k].path===r.path);check("actual-leaf/"+r.path,!!k&&I.actual_delta.find(d=>d.path===r.path)?.sha===r.git_blob&&H(B[k]).git_blob===r.git_blob);}
 const names=[...s.matchAll(/^(?:private )?(?:def|theorem) (\w+)/gm)].map(m=>m[1]);
 const publicNames=[...s.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]);
 check("47-unique-declarations",names.length===47&&new Set(names).size===47);
 check("two-public-declarations",eq(publicNames,["actual196_one_four_six_two_incoming","actual196_nine_fourteen_ten_three_return_frontier"]));
 check("one-accepted-import",eq(s.match(/^import .+$/gm),["import P196.Foundations.LychrelDigitSums"]));
 check("only-candidate-audit-import",eq(a.match(/^import .+$/gm),["import "+I.module]));
 check("source-only-status",api.status==="SOURCE_ONLY_UNCOMPILED"&&status.status==="SOURCE_ONLY_UNCOMPILED"&&!status.native_verified&&!status.independent_source_review);
 check("no-unsupported-tactic-or-admission-shortcut",! /\b(?:by_contra|sorry|admit|native_decide|axiom)\b/.test(s));
 check("strict-options",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"].every(x=>count(s,x)===1&&count(a,x)===1));
 check("no-old-fourth2-public-call",!s.includes("actual196_nine_fourteen_ten_two_three_predecessor_profile"));
 check("literal-template-count",dep.literal_declarations.length===37);
 for(const d of dep.literal_declarations){
   const expected=decl(B[d.donor],d.name),current=decl(s,d.name);
   check("literal-template/"+d.name,current===expected);
   pin("decl-pin/"+d.name,current,d.pin);
 }
 check("only-Foundation-is-Lean-dependency",eq(dep.imports,["P196.Foundations.LychrelDigitSums"]));
 check("new-private-and-public-count",dep.new_or_adapted_private_declarations===8&&dep.public_endpoints===2&&dep.declaration_count===47);
 check("Foundation-ordinary-pin",H(B.foundation).git_blob===dep.ordinary_foundation_read.git_blob);
 check("Foundation-actual-width-supplier",B.foundation.includes("theorem numeric196_width_bounds")&&B.foundation.includes("theorem decimalLength_of_canonical"));
 const examplesA=examples(a);
 check("two-complete-audit-examples",examplesA.length===2);
 const eps=publicNames.map(n=>I.module+"."+n);
 check("exact-api-endpoints",eq(api.endpoints,eps));
 check("numeric-imported-type-count",api.explicit_imported_types===2&&api.full_type_count===2);
 for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"]){
   check("complete-map/"+key,eq(Object.keys(api[key]).sort(),[...eps].sort()));
 }
 publicNames.forEach((n,i)=>{
   const ep=eps[i],t=raw(s,n),ar=args(t);
   check("raw-byte-count/"+n,H(t).bytes===[1023,4010][i]);
   check("caller-count/"+n,ar.length===9&&api.explicit_argument_counts[ep]===9);
   check("ordered-callers/"+n,eq(api.argument_order[ep],ar));
   check("full-audit-type/"+n,examplesA[i].type===t);
   check("exact-audit-call/"+n,eq(examplesA[i].call,[ep,...ar]));
   check("source-print/"+n,count(s,"#print axioms "+ep)===1);
   check("audit-print/"+n,count(a,"#print axioms "+ep)===1);
   check("raw-public-map/"+n,api.raw_public_types[ep]===t);
   check("raw-expanded-map/"+n,api.raw_expanded_types[ep]===t);
   check("public-map/"+n,api.full_public_types[ep]===t.trim());
   check("expanded-map/"+n,api.full_expanded_types[ep]===t.trim());
 });
 check("print-total",count(s,"#print axioms ")===2&&count(a,"#print axioms ")===2);
 pin("source-api-pin",s,api.source);pin("audit-api-pin",a,api.audit);
 for(const [label,f] of Object.entries(frames.frames)){
   check("adapted-before/"+label,B.current_port.includes(f.before));
   check("adapted-after/"+label,s.includes(f.after));
   check("adapted-change/"+label,f.before!==f.after);
 }
 const first=decl(s,"growing_nine_fourteen_ten_three_impossible");
 check("growing-first-head-and-two-exact-scalars",first.includes("growing_head_nine")&&first.includes("growing_fourteen_second")&&first.includes("growing_ten_third"));
 check("growing-first-fourth3-applies-new-bound",first.includes("3 hc hd (by decide) he3.symm"));
 const lower=decl(s,"growing_fourth_below_four_impossible");
 check("fourth-lower-bound3",lower.includes("(hy : y ≤ 3)")&&lower.includes("(5+9*b+c)%10")&&lower.includes("rcases hbCases")&&lower.includes("rcases hcCases"));
 const ng=decl(s,"nongrowing_nine_fourteen_ten_three");
 check("new-ng-fourth-interface",ng.includes("(h3 : nextColumns p L 3 = 3)")&&ng.includes("carry p (L-4) = 1"));
 check("new-ng-fourth-cell",ng.includes("ng_cell p L 3 0 1 3")&&decl(s,"ng_0_1_3").includes("x = 11 ∧ a = 1 ∧ b = 1"));
 const ts=decl(s,"growing_one_four_six_third"),fs=decl(s,"two_after_affine_three_scalar");
 check("terminal-third-exact-6",ts.includes("(x+b)%10+(3+9*b+c)%10 = 6")&&ts.includes("x = 3+9*c"));
 check("terminal-fourth-exact-2",fs.includes("(x+c)%10+(3+9*c+d)%10 = 2")&&fs.includes("c = 1 ∧ d = 0 ∧ x = 9 ∧ e = 0"));
 for(const n of ["growing_one_four_six_third","two_after_affine_three_scalar"]){
   const x=decl(s,n);check("abstract-bit-splits/"+n,count(x,"rcases ")===3&&!x.includes("let "));
 }
 const width=decl(s,"nine_last_column_width_nine");
 for(const n of [4,5,6,7,8])check("width-case/"+n,width.includes("L = "+n));
 check("width-reflection-parity-overlap",count(width,"ha.2.2.2.1")===3&&width.includes("ha.2.2.2.2 3")&&width.includes("change carry p 4 = 0 at hh4"));
 const standalone=decl(s,"actual196_one_four_six_two_incoming");
 check("physical-positivity-not-false-universal",standalone.includes("have hpositive := ha.2.1")&&standalone.includes("columnSum p L 0 = 0"));
 check("standalone-source-width-and-map",standalone.includes("9 ≤ L ∧ L+1 = W")&&standalone.includes("[10,3+9*b,12,9]")&&standalone.includes("[0,1,b,1,1]")&&standalone.includes("[1,b,1,0,0]"));
 const main=decl(s,"actual196_nine_fourteen_ten_three_return_frontier"),mt=raw(s,"actual196_nine_fourteen_ten_three_return_frontier");
 for(const token of ["14 ≤ k","10 ≤ W","16 ≤ k","Canonical (orbit 196 (k-1)) p W","Canonical (orbit 196 (k-2)) q W","Canonical (orbit 196 (k-3)) r N","Canonical (orbit 196 (k-4)) s M","Admissible W (columnSum p W)","Admissible W (columnSum q W)","Admissible N (columnSum r N)","Admissible M (columnSum s M)","9 ≤ N","9 ≤ M ∧ M+1 = N","N+1 = W","N = W","[4,17,4,11]","[0,1,0,1,1]","[2,8,12,5]","[0,0,1,0,0]","[1,4,6,2]","[0,0,0,0,1]","[10,3+9*b,12,9]","[11,6+9*z,15,9]","z = carry (columnSum r N) (N-1)"]){
   check("full-history-clause/"+token,mt.includes(token));
 }
 check("four-whole-column-joins",count(mt,"∀ i : Nat, i < ")===4);
 check("both-third-predecessor-alternatives",main.includes("by_cases hngR")&&main.includes("Or.inl ?_")&&main.includes("Or.inr ?_"));
 check("exact-three-clock-normalizations",main.includes("k-1-1 = k-2")&&main.includes("k-2-1 = k-3")&&main.includes("k-3-1 = k-4"));
 check("same-r-used-for-terminal-incoming",main.includes("actual196_one_four_six_two_incoming (k-3) N r hcanR"));
 check("same-r-clock-bound",main.includes("canonical_clock_width_upper (k-3) N r hcanR"));
 check("width-in-both-branches",main.includes("hN10")&&main.includes("have hN9 := nine_last_column_width_nine"));
 check("both-residuals-documented",obligations.branches.length===2&&obligations.branches.every(x=>x.status==="RETAINED_NECESSARY_ALTERNATIVE"));
 check("no-census-or-native",obligations.new_scalar_census_runs===0&&obligations.old_scalar_replays===0&&obligations.native_pending);
 check("fresh-owned-dedup",I.dedup.exact_code_hits===0&&I.dedup.issue505_pages===6&&I.dedup.claim_readback_exact);
 check("ordinary-input-boundary",!I.execution_boundary.original_terminal_or_log_bodies&&!I.execution_boundary.archive_bodies&&!I.execution_boundary.opaque_object_bodies&&!I.execution_boundary.old_suite_replay&&!I.execution_boundary.arithmetic_enumeration&&!I.execution_boundary.native_execution);
 return {schema:"p196-nine-fourteen-ten-three-author-checks-v1",source_commit:I.source_commit,checks_passed:rows.filter(r=>r.passed).length,checks_failed:rows.filter(r=>!r.passed).length,checks:rows};
}

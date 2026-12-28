function checkReview(I,B,H){
 const rows=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),check=(id,p)=>rows.push({id,passed:!!p}),count=(s,t)=>s.split(t).length-1;
 function pin(id,s,p){const q=H(s);for(const k of ["bytes","sha256","git_blob"])check(id+"/"+k,q[k]===p[k]);}
 function decl(s,n){const m=new RegExp("^(?:private )?(?:theorem|def) "+n+"(?=\\s|\\()","m").exec(s);if(!m)throw Error(n);const t=s.slice(m.index),e=/\n(?:(?:private )?(?:theorem|def) |end |#print axioms )/.exec(t);let d=e?t.slice(0,e.index):t;const x=d.lastIndexOf("\n/--");if(x>=0)d=d.slice(0,x);return d.trimEnd();}
 function raw(s,n){const d=decl(s,n);return d.slice(d.indexOf(n)+n.length,d.indexOf(":= by"));}
 function args(t){let i=0;const out=[];while(i<t.length){while(i<t.length&&/\s/.test(t[i]))i++;if(t[i]===":")break;if(t[i]!=="(")throw Error("Explicit binder");let j=i+1,d=1;while(j<t.length&&d){if(t[j]==="(")d++;if(t[j]===")")d--;j++;}const b=t.slice(i+1,j-1);out.push(...b.slice(0,b.indexOf(":")).trim().split(/\s+/));i=j;}return out;}
 function examples(s){return [...s.matchAll(/^example(?=\s)/gm)].map((m,i,a)=>{let d=s.slice(m.index,i+1<a.length?a[i+1].index:undefined);d=d.split("\n#print ")[0];const p=d.indexOf(":= by");return {type:d.slice(7,p),call:d.slice(p+5).trim().replace(/^exact\s+/,"").split(/\s+/)};});}
 for(const [k,r]of Object.entries(I.references)){check("input/ordinary/"+k,!/\.(?:olean|trace|zip|tar)(?:\.|$)|(?:ORIGINAL_LOG|FAILED_COMPILE_EXCERPT)/.test(r.path));pin("input/"+k,B[k],r);}
 for(const [k,r]of Object.entries(I.actual_metadata))pin("metadata/"+k,r.body,r.pin);
 const M=Object.fromEntries(Object.entries(I.actual_metadata).map(([k,r])=>[k,JSON.parse(r.body)])),S=B.source,U=B.audit,A=JSON.parse(B.api),D=JSON.parse(B.dependency),OldD=JSON.parse(B.previous_dependency),X=JSON.parse(B.delta),St=JSON.parse(B.status),E=JSON.parse(B.scalars),AI=JSON.parse(B.author_inputs),AR=JSON.parse(B.author_report),AC=JSON.parse(B.author_checks),Rec=JSON.parse(B.receipt);
 const src=M["source-meta"],prior=M["previous-meta"],am=M["author-meta"],fm=M["final-meta"];
 check("ancestry/source-current",src.sha===I.source_commit&&src.tree.sha===M["source-diff"].commit.tree.sha);
 check("ancestry/current-one-parent",src.parents.length===1&&src.parents[0].sha===prior.sha);
 check("ancestry/author-one-parent",am.parents.length===1&&am.parents[0].sha===src.sha);
 check("ancestry/final-one-parent",fm.sha===I.author_final&&fm.parents.length===1&&fm.parents[0].sha===am.sha);
 check("actual/initial-eight-additions",M["previous-diff"].files.length===8&&M["previous-diff"].files.every(x=>x.status==="added"&&x.filename.startsWith(I.prefix+"/")));
 check("actual/corrected-one-document",M["source-diff"].files.length===1&&M["source-diff"].files[0].status==="modified"&&M["source-diff"].files[0].filename===I.prefix+"/DEPENDENCY_BINDING.json");
 check("actual/author-seven-additions",M["author-diff"].files.length===7&&M["author-diff"].files.every(x=>x.status==="added"&&x.filename.startsWith(I.prefix+"/")));
 check("actual/final-one-receipt",M["final-diff"].files.length===1&&M["final-diff"].files[0].status==="added"&&M["final-diff"].files[0].filename===I.prefix+"/PUBLICATION_READBACK.json");
 const core={source:"sources/TenFourSixFourThirteenReturnFrontier.lean.txt",audit:"sources/ImportedAudit.lean.txt",api:"API_BINDINGS.json",dependency:"DEPENDENCY_BINDING.json",delta:"SOURCE_DELTA.json",scalars:"SCALAR_EVIDENCE.json",status:"SOURCE_STATUS.json",mathematics:"MATHEMATICS.md"};
 for(const [k,n]of Object.entries(core)){const path=I.prefix+"/"+n,f=M["source-diff"].files.find(x=>x.filename===path)||M["previous-diff"].files.find(x=>x.filename===path);check("actual/current-leaf/"+k,!!f&&f.sha===H(B[k]).git_blob);check("author/complete-input-copy/"+k,AI.files[n]===B[k]);const r=Rec.core_files.find(x=>x.path===path);check("receipt/core/"+k,!!r&&r.whole&&["bytes","sha256","git_blob"].every(y=>r[y]===H(B[k])[y]));}
 const normalized=JSON.parse(JSON.stringify(D));delete normalized.literal_helper_donor.metadata_correction;normalized.literal_helper_donor.commit=OldD.literal_helper_donor.commit;normalized.literal_helper_donor.path=OldD.literal_helper_donor.path;
 check("documentary/only-donor-locator-correction",eq(normalized,OldD));check("documentary/source-audit-unchanged",AI.partial.source===S&&AI.partial.audit===U);
 const imports=[...S.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),accepted=["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"];
 check("imports/exact-accepted-two",eq(imports,accepted)&&eq(D.imports,accepted)&&eq(St.imports,accepted));
 check("imports/no-pending-module",D.pending_module_imports.length===0&&!imports.some(x=>x.includes("TenFourSixFifteen")));
 check("imports/accepted-records",eq(D.accepted_imports.map(x=>x.module),accepted));
 check("audit/only-target-import",eq([...U.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),[I.module]));
 for(const x of ["set_option autoImplicit false","set_option Elab.async false"])check("strict/source-audit/"+x,S.includes(x)&&U.includes(x));
 check("strict/no-proof-escape",!/\b(?:sorry|admit|native_decide|unsafe)\b|^axiom /m.test(S));
 check("strict/no-unavailable-by-contra",!/\bby_contra\b/.test(S));
 check("strict/measured-failing-helper-absent",!S.includes("two_eleven_growing_second_scalar"));
 check("strict/no-post-rewrite-decide",!/^\s*rw \[[^\n]+\]\n\s*decide\s*$/m.test(S));
 const decs=[...S.matchAll(/^(private )?(theorem|def) (\w+)/gm)],pub=decs.filter(x=>!x[1]).map(x=>x[3]);
 check("source/whole21-declarations",decs.length===21&&X.total_declarations===21);check("source/private19",decs.filter(x=>x[1]).length===19);
 check("source/two-public-endpoints",eq(pub.map(n=>I.module+"."+n),A.endpoints)&&A.endpoints.length===2);
 check("api/numeric-imported-two",typeof A.explicit_imported_types==="number"&&A.explicit_imported_types===2&&A.full_type_count===2);
 const ex=examples(U);check("audit/two-complete-examples",ex.length===2);
 for(const field of ["raw_public_types","raw_expanded_types","full_public_types","full_expanded_types","argument_order","explicit_argument_counts"])check("api/full-keyset/"+field,eq(Object.keys(A[field]).sort(),A.endpoints.slice().sort()));
 for(let i=0;i<pub.length;i++){const n=pub[i],ep=I.module+"."+n,r=raw(S,n),ar=args(r);
  check("api/raw-public/"+n,A.raw_public_types[ep]===r);check("api/raw-expanded/"+n,A.raw_expanded_types[ep]===r&&ex[i].type===r);
  check("api/full-public/"+n,A.full_public_types[ep]===r.trim());check("api/full-expanded/"+n,A.full_expanded_types[ep]===r.trim());
  check("api/raw-bytes/"+n,H(r).bytes===[1752,300][i]);check("api/full-bytes/"+n,H(r.trim()).bytes===[1746,294][i]);
  check("api/thirteen-callers/"+n,ar.length===13&&A.explicit_argument_counts[ep]===13);
  check("audit/exact-application/"+n,eq(ex[i].call,[ep,...ar])&&eq(A.argument_order[ep],ar));
  check("axioms/source-print/"+n,count(S,"#print axioms "+ep)===1);check("axioms/audit-print/"+n,count(U,"#print axioms "+ep)===1);
  check("author/maps-attributed/"+n,["raw_public_types","raw_expanded_types","full_public_types","full_expanded_types"].every(x=>AR[x][ep]===A[x][ep]));
 }
 const donor=D.literal_helper_donor;check("donor/exact-current-locator",donor.commit===I.references.donor.commit&&donor.path===I.references.donor.path);
 pin("donor/full-body",B.donor,donor);check("donor/complete-author-input-copy",AI.donor.content===B.donor&&AI.donor.sha===H(B.donor).git_blob);
 check("donor/exact-fourteen",donor.declarations.length===14&&X.literal_helpers.length===14&&Object.keys(AI.donor_blocks).length===14);
 for(const n of donor.declarations){const a=decl(B.donor,n),b=decl(S,n),p=X.literal_helpers.find(x=>x.name===n);check("donor/whole-literal/"+n,a===b);check("donor/author-custody/"+n,AI.donor_blocks[n]===b+"\n\n");pin("donor/block-pin/"+n,b+"\n\n",p);}
 const features={
 "ng_zero_bit_four_thirteen": [
  "(hn : NgCell x 0 b (4+9*c) l h)",
  "x = 2+10*b+4*c ∧ l = b ∧ h = c",
  "have hbCases : b = 0 ∨ b = 1",
  "have hcCases : c = 0 ∨ c = 1",
  "rcases hbCases with rfl | rfl <;> rcases hcCases with rfl | rfl"
 ],
 "growing_ten_four_six_four_thirteen_fourth_scalar": [
  "(_hback : v = (x+t)/10)",
  "(_hemit : 4+9*c = (x+a)%10+(1+9*a+v)%10)",
  "c = 0 ∧ x = 3+9*v",
  "have haCases : a = 0 ∨ a = 1",
  "have hvCases : v = 0 ∨ v = 1",
  "have hcCases : c = 0 ∨ c = 1"
 ],
 "ten_four_six_four_thirteen_growing_width_seven": [
  "L = 4 ∨ L = 5 ∨ L = 6",
  "ha.2.2.2.1 0",
  "ha.2.2.2.1 1",
  "ha.2.2.2.1 2",
  "rw [hind,h0,h3]",
  "rw [hind,h1,h3]",
  "rw [hind,h2,h3]"
 ],
 "incoming_ten_four_six_four_thirteen_nongrowing_profile": [
  "[5,2,3+4*b,2+10*b+4*c]",
  "[0,0,0,0,b]",
  "[0,0,0,b,c]",
  "ng_cell p L 0 0 0 10",
  "ng_cell p L 1 0 0 4",
  "ng_cell p L 2 0 0 (6+9*b)",
  "ng_cell p L 3 0 b (4+9*c)",
  "change carry p 4 = b at hl4",
  "change carry p (L-4) = c at hh4"
 ],
 "incoming_ten_four_six_four_thirteen_growing_profile": [
  "b = 0 ∧ c = 0 ∧ 7 ≤ L",
  "[9,14,1+9*a,3+9*v]",
  "[0,0,1,a,v]",
  "[1,1,a,v,t]",
  "(L = 7 → v = 1)",
  "let a := carry p (L-2)",
  "let v := carry p (L-3)",
  "let t := carry p (L-4)",
  "(p 2) a v b hx2 hab hvb hb hback2 he2",
  "(p 3) a v t c hx3 hab hvb htb hc hback3 he3",
  "have hl2 : carry p 2 = 1",
  "have hl3 : carry p 3 = a",
  "have hl4 : carry p 4 = v",
  "ha.2.2.2.2 3",
  "rw [hp3] at hcentral"
 ],
 "actual196_ten_four_six_four_thirteen_incoming": [
  "0 < k ∧ (k-1) < k",
  "Canonical (orbit 196 (k-1)) p L",
  "Admissible L (columnSum p L)",
  "nextWidth (columnSum p L) L = W",
  "(∀ i : Nat, i < W",
  "[5,2,3+4*b,2+10*b+4*c]",
  "[0,0,0,0,b]",
  "[0,0,0,b,c]",
  "[9,14,1+9*a,3+9*v]",
  "[0,0,1,a,v]",
  "[1,1,a,v,t]",
  "L+1 = W",
  "b = 0 ∧ c = 0 ∧ 7 ≤ L",
  "(L = 7 → v = 1)",
  "(hjoin 0 (by omega)).trans h0",
  "(hjoin 1 (by omega)).trans h1",
  "(hjoin 2 (by omega)).trans h2",
  "(hjoin 3 (by omega)).trans h3",
  "by_cases hng : carry (columnSum p L) L = 0",
  "Or.inl ⟨hLW,hng,hpre,hlow,hhigh⟩",
  "Or.inr ⟨hplus,hg,hb0,hc0,hL7",
  "(columnSum p L) L b c ha hL hb hc hng",
  "(columnSum p L) L b c ha hL hb hc hg"
 ],
 "actual196_ten_four_six_four_thirteen_width_lower": [
  "7 ≤ W ∧ (W = 7 → c = 0)",
  "NormalizationBridge.canonical_admissible (orbit 196 k) d W hcanon",
  "W = 5 ∨ W = 6",
  "rcases hcases with hfive | hsix",
  "k W d b c hb hc hcanon hW h0 h1 h2 h3",
  "haP.2.2.2.2 2",
  "rw [hp.2.2.1] at hcentralP",
  "rcases hg with ⟨hplus,_hg,_hbzero,_hczero,hL7,_rest⟩",
  "haD.2.2.2.1 2",
  "W-1-2 = 3",
  "rw [hind,h2,h3] at hsym",
  "haD.2.2.2.2 3",
  "rw [h3] at hcentral"
 ]
};
 for(const [n,parts]of Object.entries(features)){const d=decl(S,n);for(let i=0;i<parts.length;i++)check("proof-obligation/"+n+"/"+i,d.includes(parts[i]));}
 const incoming=decl(S,pub[0]),growth=decl(S,"incoming_ten_four_six_four_thirteen_growing_profile");
 check("actual/single-same-predecessor",count(incoming,"actual_predecessor k W d hk hcanon hW")===1);
 check("actual/positive-clock-first",incoming.indexOf("have hk := actual_positive_clock")<incoming.indexOf("actual_predecessor k W"));
 check("growing/no-let-substitution-cases",!growth.includes("rcases hab with rfl")&&!growth.includes("rcases hvb with rfl"));
 check("author/count-attribution-only",AR.checks_passed===61&&AR.checks_failed===0&&AC.checks_passed===61&&AC.checks_failed===0&&I.execution_boundary.author_checker_executions===0);
 check("scalars/saved-not-rerun",E.cases.length===2&&E.cases.every(x=>x.states===304&&x.counterexamples.length===0)&&E.executions_per_case===1&&I.execution_boundary.retained_scalar_census_executions===0);
 check("status/pending-current",St.status==="SOURCE_ONLY_UNCOMPILED"&&St.native_acceptance===false&&A.native_acceptance===false);
 check("status/retained-alternatives",St.unresolved.includes("Both alternatives remain"));
 for(const [k,v]of Object.entries(I.execution_boundary))check("boundary/zero-"+k,v===0);
 return {schema:"p196-four-thirteen-current-source-api-checks-v1",checks_passed:rows.filter(x=>x.passed).length,checks_failed:rows.filter(x=>!x.passed).length,checks:rows,qualification:"Independent current source/API/custody and proof-obligation bindings; mathematical findings are recorded separately. No Lean, author suite, scalar enumeration, original or opaque read."};
}

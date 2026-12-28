function checkReview(I,B,H){
 const rows=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),check=(id,p)=>rows.push({id,passed:!!p}),count=(s,t)=>s.split(t).length-1;
 function pin(id,s,p){const q=H(s);for(const k of ["bytes","sha256","git_blob"])check(id+"/"+k,q[k]===p[k]);}
 function decl(s,n){const m=new RegExp("^(?:private )?(?:theorem|def) "+n+"(?=\\s|\\()","m").exec(s);if(!m)throw Error(n);const t=s.slice(m.index),e=/\n(?:(?:private )?(?:theorem|def) |end |#print axioms )/.exec(t);let d=e?t.slice(0,e.index):t;const x=d.lastIndexOf("\n/--");if(x>=0)d=d.slice(0,x);return d.trimEnd();}
 function raw(s,n){const d=decl(s,n);return d.slice(d.indexOf(n)+n.length,d.indexOf(":= by"));}
 function args(t){let i=0;const out=[];while(i<t.length){while(i<t.length&&/\s/.test(t[i]))i++;if(t[i]===":")break;if(t[i]!=="(")throw Error("Explicit binder");let j=i+1,d=1;while(j<t.length&&d){if(t[j]==="(")d++;if(t[j]===")")d--;j++;}const b=t.slice(i+1,j-1);out.push(...b.slice(0,b.indexOf(":")).trim().split(/\s+/));i=j;}return out;}
 function examples(s){return [...s.matchAll(/^example(?=\s)/gm)].map((m,i,a)=>{let d=s.slice(m.index,i+1<a.length?a[i+1].index:undefined);d=d.split("\n#print ")[0];const p=d.indexOf(":= by");return {type:d.slice(7,p),call:d.slice(p+5).trim().replace(/^exact\s+/,"").split(/\s+/)};});}

 for(const [k,r]of Object.entries(I.references)){check("input/ordinary/"+k,!/\.(?:olean|trace|zip|tar)(?:\.|$)|(?:ORIGINAL_LOG|FAILED_COMPILE_EXCERPT)/.test(r.path));pin("input/"+k,B[k],r);}
 for(const [k,r]of Object.entries(I.actual_metadata))pin("metadata/"+k,r.body,r.pin);
 const M=Object.fromEntries(Object.entries(I.actual_metadata).map(([k,r])=>[k,JSON.parse(r.body)])),S=B.source,U=B.audit,A=JSON.parse(B.api),D=JSON.parse(B.dependency),X=JSON.parse(B.delta),K=JSON.parse(B.chain),St=JSON.parse(B.status),AI=JSON.parse(B.author_inputs),AR=JSON.parse(B.author_report),AC=JSON.parse(B.author_checks),Rec=JSON.parse(B.receipt);
 const src=M["source-meta"],am=M["author-meta"],fm=M["final-meta"];
 check("ancestry/source-current",src.sha===I.source_commit&&src.tree.sha===M["source-diff"].commit.tree.sha);
 check("ancestry/source-two-actual-parents",eq(src.parents.map(x=>x.sha),["0a51b30c5e21f4f70dedb22b71ea94a3ca7ba165","9ea22c192e535cbb607cb9f0f9841ea2f06fa3db"]));
 check("ancestry/author-one-parent",am.parents.length===1&&am.parents[0].sha===src.sha);
 check("ancestry/final-one-parent",fm.sha===I.author_final&&fm.parents.length===1&&fm.parents[0].sha===am.sha);
 const core={source:"sources/NineFourteenOneThreeObstruction.lean.txt",audit:"sources/ImportedAudit.lean.txt",api:"API_BINDINGS.json",dependency:"DEPENDENCY_BINDING.json",delta:"SOURCE_DELTA.json",chain:"CHAIN.json",status:"SOURCE_STATUS.json",mathematics:"MATHEMATICS.md"};
 const additions=M["source-diff"].files;
 check("actual/current-eight-core-additions",additions.filter(x=>x.filename.startsWith(I.prefix+"/")).length===8&&additions.every(x=>x.status==="added"));
 check("actual/separate-prior-review-graft",additions.length===21&&additions.filter(x=>!x.filename.startsWith(I.prefix+"/")).every(x=>x.filename.startsWith("research/checkpoints/serotine134-ten-four-six-four-thirteen-independent-review/")));
 check("actual/author-six-additions",M["author-diff"].files.length===6&&M["author-diff"].files.every(x=>x.status==="added"&&x.filename.startsWith(I.prefix+"/")));
 check("actual/final-receipt-only",M["final-diff"].files.length===1&&M["final-diff"].files[0].status==="added"&&M["final-diff"].files[0].filename===I.prefix+"/PUBLICATION_READBACK.json");
 for(const [k,n]of Object.entries(core)){const f=additions.find(x=>x.filename===I.prefix+"/"+n);check("actual/current-leaf/"+k,!!f&&f.sha===H(B[k]).git_blob);check("author/complete-input-copy/"+k,AI.files[n]===B[k]);const r=Rec.core_files.find(x=>x.path===n);check("receipt/core/"+k,!!r&&r.complete&&["bytes","sha256","git_blob"].every(y=>r[y]===H(B[k])[y]));}
 const afiles={author_report:"AUTHOR_REPORT.json",author_inputs:"author_checks/INPUTS.json",author_checks:"author_checks/CHECKS.json",author_checker:"author_checks/check.cjs",author_hash:"author_checks/hash_runtime.cjs",author_reproducer:"author_checks/reproduce.mjs"};
 for(const [k,n]of Object.entries(afiles)){const f=M["author-diff"].files.find(x=>x.filename===I.prefix+"/"+n),r=Rec.author_files.find(x=>x.path===n);check("actual/author-leaf/"+k,!!f&&f.sha===H(B[k]).git_blob);check("receipt/author/"+k,!!r&&r.complete&&["bytes","sha256","git_blob"].every(y=>r[y]===H(B[k])[y]));}
 check("actual/receipt-leaf",M["final-diff"].files[0].sha===H(B.receipt).git_blob);
 const imports=[...S.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),accepted=["P196.Foundations.LychrelDigitSums"];
 check("imports/only-accepted-foundation",eq(imports,accepted)&&eq(D.imports,accepted)&&eq(D.accepted_imports.map(x=>x.module),accepted));
 check("imports/no-pending-module",D.pending_module_imports.length===0);
 check("audit/only-current-module",eq([...U.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),[I.module]));
 for(const x of ["set_option autoImplicit false","set_option Elab.async false"])check("strict/source-audit/"+x,S.includes(x)&&U.includes(x));
 check("strict/source-no-proof-escape",!/\b(?:sorry|admit|native_decide|unsafe)\b|^axiom /m.test(S));
 check("strict/no-unavailable-by-contra",!/\bby_contra\b/.test(S));
 check("strict/measured-failing-helper-absent",!S.includes("two_eleven_growing_second_scalar")&&X.failed_two_eleven_helper_present===false);
 check("strict/no-post-rewrite-decide",!/^\s*rw \[[^\n]+\]\n\s*decide\s*$/m.test(S));
 check("source/namespace",S.includes("namespace "+I.module+"\n")&&S.endsWith("end "+I.module+"\n"));

 const decs=[...S.matchAll(/^(private )?(theorem|def) (\w+)/gm)],pub=decs.filter(x=>!x[1]).map(x=>x[3]);
 check("source/all39-declarations",decs.length===39&&X.total_declarations===39&&new Set(decs.map(x=>x[3])).size===39);
 check("source/private33",decs.filter(x=>x[1]).length===33);
 check("source/six-public-endpoints",eq(pub.map(n=>I.module+"."+n),A.endpoints)&&A.endpoints.length===6);
 check("api/numeric-imported-six",typeof A.explicit_imported_types==="number"&&A.explicit_imported_types===6&&A.full_type_count===6);
 const ex=examples(U);check("audit/six-complete-examples",ex.length===6);
 for(const field of ["raw_public_types","raw_expanded_types","full_public_types","full_expanded_types","argument_order","explicit_argument_counts"])check("api/full-keyset/"+field,eq(Object.keys(A[field]).sort(),A.endpoints.slice().sort()));
 for(let i=0;i<pub.length;i++){const n=pub[i],ep=I.module+"."+n,r=raw(S,n),ar=args(r);
  check("api/raw-public/"+n,A.raw_public_types[ep]===r);check("api/raw-expanded/"+n,A.raw_expanded_types[ep]===r&&ex[i].type===r);
  check("api/full-public/"+n,A.full_public_types[ep]===r.trim());check("api/full-expanded/"+n,A.full_expanded_types[ep]===r.trim());
  check("api/raw-bytes/"+n,H(r).bytes===[202,217,218,218,218,286][i]);check("api/full-bytes/"+n,H(r.trim()).bytes===[196,211,212,212,212,280][i]);
  check("api/exact-caller-count/"+n,ar.length===[8,9,9,9,9,13][i]&&A.explicit_argument_counts[ep]===ar.length);
  check("audit/exact-application/"+n,eq(ex[i].call,[ep,...ar])&&eq(A.argument_order[ep],ar));
  check("axioms/audit-six-requests/"+n,count(U,"#print axioms "+ep)===1);
  check("author/full-maps-attributed/"+n,["raw_public_types","raw_expanded_types","full_public_types","full_expanded_types"].every(x=>AR[x][ep]===A[x][ep]));
 }
 check("axioms/source-zero-diagnostic-commands",!/^#print axioms /m.test(S));
 check("axioms/audit-exact-six",count(U,"#print axioms ")===6);
 check("api/full-expanded-equality",A.full_expanded_audit_matches_public_type_byte_for_byte===true);
 for(const [n,r]of Object.entries(D.literal_donors)){const k="donor_"+n;check("donor/exact-locator/"+n,r.commit===I.references[k].commit&&r.path===I.references[k].path);pin("donor/whole/"+n,B[k],r);check("donor/author-complete-copy/"+n,AI.donors[n]===B[k]);}
 check("donor/exact21-count",Object.keys(X.literal_private_helpers).length===21&&X.literal_private_count===21&&Object.keys(AI.literal_blocks).length===21);
 for(const [n,r]of Object.entries(X.literal_private_helpers)){const a=decl(B["donor_"+r.donor],n),b=decl(S,n);check("donor/whole-literal/"+n,a===b);check("donor/author-custody/"+n,AI.literal_blocks[n].donor===r.donor&&AI.literal_blocks[n].body.trimEnd()===b);pin("donor/block-pin/"+n,b+"\n",r.pin);}
 pin("foundation/full-source-author-copy",AI.foundation,D.ordinary_foundation_read);
 pin("foundation/independent-whole-blob-read",AI.foundation,I.ordinary_blob_readbacks.foundation);
 check("foundation/accepted-source-identity",D.accepted_imports[0].source.git_blob===H(AI.foundation).git_blob);
 check("foundation/ordinary-blob-authority",I.ordinary_blob_readbacks.foundation.url.endsWith("/git/blobs/"+H(AI.foundation).git_blob)&&I.ordinary_blob_readbacks.foundation.complete_read===true);
 check("foundation/positive-outer-projection",AI.foundation.includes("def Admissible (L : Nat) (q : Nat → Nat) : Prop :=\n  0 < L ∧ 0 < q 0 ∧"));
 for(const n of ["numeric196_width_bounds","representation_next","canonical_admissible","decimalLength_of_canonical","folded_carry_transition","next_column_no_overflow","folded_delay_update","folded_emission_overflow"])check("foundation/existing-interface/"+n,AI.foundation.includes("theorem "+n));
 check("foundation/width-clock-inequality",AI.foundation.includes("K+11 ≤ 4*W ∧ 2*W ≤ K+7"));
 check("donor/public-wrong-target-not-used",!S.includes("ReturnedNineFourteenIncomingProfile.")&&!S.includes("NineFourteenTenTwoIncomingProfile."));
 const features={
 "ng_zero_one_zero": [
  "(h : NgCell x 0 1 0 a b)",
  "x = 10 ∧ a = 1 ∧ b = 0",
  "have haCases : a = 0 ∨ a = 1",
  "have hbCases : b = 0 ∨ b = 1",
  "rcases haCases with rfl | rfl <;> rcases hbCases with rfl | rfl"
 ],
 "ng_one_zero_one": [
  "(h : NgCell x 1 0 1 a b)",
  "x = 0 ∧ a = 0 ∧ b = 0",
  "have haCases : a = 0 ∨ a = 1",
  "have hbCases : b = 0 ∨ b = 1",
  "rcases haCases with rfl | rfl <;> rcases hbCases with rfl | rfl"
 ],
 "growing_one_four_second": [
  "(_hback : b = (x+c)/10)",
  "(_hout : (x+1)%10+(10+b)%10 = 4)",
  "x = 3+9*b",
  "have hbCases : b = 0 ∨ b = 1",
  "have hcCases : c = 0 ∨ c = 1"
 ],
 "growing_one_four_five_third": [
  "(_hback : c = (x+d)/10)",
  "(_hout : (x+b)%10+(3+9*b+c)%10 = 5)",
  "x = 2+9*c",
  "rcases hbCases with rfl | rfl <;> rcases hcCases with rfl | rfl <;>\n    rcases hdCases with rfl | rfl"
 ],
 "growing_two_eight_ten_third": [
  "(_hback : c = (x+d)/10)",
  "(_hout : (x+b)%10+(6+9*b+c)%10 = 10)",
  "x = 4+9*c",
  "rcases hbCases with rfl | rfl <;> rcases hcCases with rfl | rfl <;>\n    rcases hdCases with rfl | rfl"
 ],
 "zero_after_affine_middle_impossible": [
  "(_hr2 : 2 ≤ r) (_hr8 : r ≤ 8)",
  "(_hout : (x+b)%10+(r+9*b+c)%10 = 0) : False",
  "rcases hbCases with rfl | rfl <;> rcases hcCases with rfl | rfl"
 ],
 "growing_one_four_five_zero_impossible": [
  "(h0 : nextColumns p L 0 = 1)",
  "(h3 : nextColumns p L 3 = 0)",
  "(growing_head p L 1 ha hg h0)",
  "have hp1 := growing_one_four_second",
  "(high_transition p L 1 ha (by omega)) he1.symm",
  "affine_low_carry 3 (carry p (L-1)) 1",
  "have hp2 := growing_one_four_five_third",
  "(high_transition p L 2 ha (by omega)) he2.symm",
  "affine_low_carry 2 (carry p (L-2)) (carry p (L-1))",
  "zero_after_affine_middle_impossible 2 (p 3)",
  "hc hd he3.symm"
 ],
 "growing_two_eight_ten_zero_impossible": [
  "(h0 : nextColumns p L 0 = 2)",
  "(h3 : nextColumns p L 3 = 0)",
  "(growing_head p L 2 ha hg h0)",
  "have hp1 := growing_eight_second",
  "(high_transition p L 1 ha (by omega)) he1.symm",
  "affine_low_carry 6 (carry p (L-1)) 1",
  "have hp2 := growing_two_eight_ten_third",
  "(high_transition p L 2 ha (by omega)) he2.symm",
  "affine_low_carry 4 (carry p (L-2)) (carry p (L-1))",
  "zero_after_affine_middle_impossible 4 (p 3)",
  "hc hd he3.symm"
 ],
 "growing_nine_fourteen_one_impossible": [
  "(h2 : nextColumns p L 2 = 1)",
  "(growing_head p L 9 ha hg h0)",
  "have hp1 := growing_fourteen_second",
  "(high_transition p L 1 ha (by omega)) he1.symm",
  "five_nine_low_carry (carry p (L-1)) 1",
  "exact small_growing_output_impossible",
  "(p 2) (carry p (L-1)) (carry p (L-2)) 1 hb hc (by decide) he2.symm"
 ],
 "nongrowing_two_eight_ten_zero": [
  "p 0 = 1 ∧ p 1 = 4 ∧ p 2 = 5 ∧ p 3 = 0",
  "carry p 1 = 0 ∧ carry p 2 = 0 ∧ carry p 3 = 0 ∧ carry p 4 = 0",
  "carry p (L-1) = 0 ∧ carry p (L-2) = 0 ∧ carry p (L-3) = 0 ∧ carry p (L-4) = 0",
  "ng_cell p L 0 0 0 2",
  "ng_cell p L 1 0 0 8",
  "ng_cell p L 2 0 0 10",
  "ng_cell p L 3 0 0 0"
 ],
 "nongrowing_four_seventeen_zero_one": [
  "p 0 = 2 ∧ p 1 = 8 ∧ p 2 = 10 ∧ p 3 = 0",
  "carry p 1 = 0 ∧ carry p 2 = 0 ∧ carry p 3 = 1 ∧ carry p 4 = 0",
  "carry p (L-1) = 0 ∧ carry p (L-2) = 1 ∧ carry p (L-3) = 0 ∧ carry p (L-4) = 0",
  "ng_cell p L 0 0 0 4",
  "ng_cell p L 1 0 0 17",
  "ng_cell p L 2 0 1 0",
  "ng_cell p L 3 1 0 1",
  "ng_zero_one_zero",
  "ng_one_zero_one"
 ],
 "nongrowing_nine_fourteen_one_three": [
  "p 0 = 4 ∧ p 1 = 17 ∧ p 2 = 0 ∧ p 3 = 1",
  "carry p 1 = 0 ∧ carry p 2 = 1 ∧ carry p 3 = 0 ∧ carry p 4 = 0",
  "carry p (L-1) = 1 ∧ carry p (L-2) = 0 ∧ carry p (L-3) = 0 ∧ carry p (L-4) = 1",
  "ng_cell p L 0 0 0 9",
  "ng_cell p L 1 0 1 14",
  "ng_cell p L 2 1 0 1",
  "ng_cell p L 3 0 0 3",
  "ng_0_1_14",
  "ng_one_zero_one"
 ],
 "no_admissible_into_one_four_five_zero": [
  "by_cases hng : carry p L = 0",
  "ng_zero_zero (p 0) 1",
  "have hzero : p 0 = 0",
  "have hpositive := ha.2.1",
  "have hg : carry p L = 1",
  "exact growing_one_four_five_zero_impossible p L ha hL hg h0 h1 h2 h3"
 ],
 "actual196_not_one_four_five_zero": [
  "exact no_admissible_into_one_four_five_zero (columnSum p L) L ha hL ho0 ho1 ho2 ho3"
 ],
 "actual196_not_two_eight_ten_zero": [
  "nongrowing_two_eight_ten_zero (columnSum p L) L ha hL hng ho0 ho1 ho2 ho3",
  "exact actual196_not_one_four_five_zero (k-1) L p hcanP (by omega) hp0 hp1 hp2 hp3",
  "exact growing_two_eight_ten_zero_impossible (columnSum p L) L ha hL hg ho0 ho1 ho2 ho3"
 ],
 "actual196_not_four_seventeen_zero_one": [
  "nongrowing_four_seventeen_zero_one (columnSum p L) L ha hL hng ho0 ho1 ho2 ho3",
  "exact actual196_not_two_eight_ten_zero (k-1) L p hcanP (by omega) hp0 hp1 hp2 hp3",
  "exact growing_four_seventeen_impossible (columnSum p L) L ha hL hg ho0 ho1"
 ],
 "actual196_not_nine_fourteen_one_three": [
  "nongrowing_nine_fourteen_one_three (columnSum p L) L ha hL hng ho0 ho1 ho2 ho3",
  "exact actual196_not_four_seventeen_zero_one (k-1) L p hcanP (by omega) hp0 hp1 hp2 hp3",
  "exact growing_nine_fourteen_one_impossible (columnSum p L) L ha hL hg ho0 ho1 ho2"
 ],
 "actual196_nine_fourteen_one_ten_three_twelve_carry_cut": [
  "by_cases ha1 : a = 1",
  "have ha0 : a = 0 := by omega",
  "by_cases hv1 : v = 1",
  "have hv0 : v = 0 := by omega",
  "apply False.elim",
  "apply actual196_not_nine_fourteen_one_three k W d hcanon hW h0 h1",
  "simpa only [ha0,Nat.mul_zero,Nat.add_zero] using h2",
  "simpa only [hv0,Nat.mul_zero,Nat.add_zero] using h3"
 ]
};

 for(const [n,parts]of Object.entries(features)){const d=decl(S,n);for(let i=0;i<parts.length;i++)check("proof-obligation/"+n+"/"+i,d.includes(parts[i]));}
 check("proof/all18-new-declarations-covered",Object.keys(features).length===18&&decs.filter(x=>!(x[3] in X.literal_private_helpers)).every(x=>x[3] in features));
 for(const n of pub.slice(1,5)){const d=decl(S,n);
  check("actual/same-canonical-predecessor/"+n,count(d,"actual_predecessor k W d hk hcanon hW")===1&&d.includes("⟨p,L,hcanP,ha,hL,hnext,hjoin⟩"));
  check("actual/positive-clock-first/"+n,d.indexOf("have hk := actual_positive_clock")<d.indexOf("actual_predecessor k W"));
  for(let i=0;i<4;i++)check("actual/exact-column-join/"+n+"/"+i,d.includes("(hjoin "+i+" (by omega)).trans h"+i));
  if(n!==pub[1])check("actual/same-width-preserved/"+n,d.includes("have hLW : L = W")&&d.includes("simpa only [nextWidth,if_pos hng] using hnext"));
 }
 check("profiles/exact-three-NG-carry-vectors",eq(K.nongrowing_edges,[
 {target:[9,14,1,3],predecessor:[4,17,0,1],low:[0,0,1,0,0],high:[0,1,0,0,1]},
 {target:[4,17,0,1],predecessor:[2,8,10,0],low:[0,0,0,1,0],high:[0,0,1,0,0]},
 {target:[2,8,10,0],predecessor:[1,4,5,0],low:[0,0,0,0,0],high:[0,0,0,0,0]}]));
 check("profiles/four-grow-exclusions-including-literal",K.growing_exclusions.length===4);
 check("profiles/no-free-let-substitution",!/\blet\s+[bcd]\s*:=/.test(S));
 check("status/source-only",St.status==="SOURCE_ONLY_UNCOMPILED"&&St.native_acceptance===false&&A.native_acceptance===false);
 check("scope/exact-final-disjunction",A.full_public_types[A.endpoints[5]].endsWith("a = 1 ∨ v = 1"));
 check("scope/original196-undecided",St.original196==="UNDECIDED"&&K.original196_resolved===false);
 check("author/attributed162-only",AR.checks_passed===162&&AR.checks_failed===0&&AC.passed===162&&AC.failed===0);
 check("author/returned-verifier-distinguished",Rec.returned_author_checks.passed===162&&Rec.returned_execution.startsWith("Exact returned CommonJS verifier"));
 check("no-scalar-census-performed",K.numerical_census_runs===0&&AR.numerical_scalar_replays===0);
 for(const [k,v]of Object.entries(I.execution_boundary))check("boundary/zero-"+k,v===0);
 return {schema:"p196-nine-fourteen-one-three-current-source-api-checks-v1",checks_passed:rows.filter(x=>x.passed).length,checks_failed:rows.filter(x=>!x.passed).length,checks:rows,qualification:"Independent whole source/API/custody and proof-obligation bindings; mathematical findings are recorded separately. No Lean, author suite, scalar enumeration, original or opaque read."};
}

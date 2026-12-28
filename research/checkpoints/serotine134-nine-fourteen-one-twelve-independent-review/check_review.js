function checkReview(I,B,H){
 const rows=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),check=(id,p)=>rows.push({id,passed:!!p}),count=(s,t)=>s.split(t).length-1;
 function pin(id,s,p){const q=H(s);for(const k of ["bytes","sha256","git_blob"])check(id+"/"+k,q[k]===p[k]);}
 function decl(s,n){const m=new RegExp("^(?:private )?(?:theorem|def) "+n+"(?=\\s|\\()","m").exec(s);if(!m)throw Error(n);const t=s.slice(m.index),e=/\n(?:(?:private )?(?:theorem|def) |end |#print axioms )/.exec(t);let d=e?t.slice(0,e.index):t;const x=d.lastIndexOf("\n/--");if(x>=0)d=d.slice(0,x);return d.trimEnd();}
 function raw(s,n){const d=decl(s,n);return d.slice(d.indexOf(n)+n.length,d.indexOf(":= by"));}
 function args(t){let i=0;const out=[];while(i<t.length){while(i<t.length&&/\s/.test(t[i]))i++;if(t[i]===":")break;if(t[i]!=="(")throw Error("Explicit binder");let j=i+1,d=1;while(j<t.length&&d){if(t[j]==="(")d++;if(t[j]===")")d--;j++;}const b=t.slice(i+1,j-1);out.push(...b.slice(0,b.indexOf(":")).trim().split(/\s+/));i=j;}return out;}
 function examples(s){return [...s.matchAll(/^example(?=\s)/gm)].map((m,i,a)=>{let d=s.slice(m.index,i+1<a.length?a[i+1].index:undefined);d=d.split("\n#print ")[0];const p=d.indexOf(":= by");return {type:d.slice(7,p),call:d.slice(p+5).trim().replace(/^exact\s+/,"").split(/\s+/)};});}

 for(const [k,r]of Object.entries(I.references)){check("reference/"+k+"/ordinary-path",!/(?:ORIGINAL_LOG|\.olean$|\.trace$|\.zip$|\.tar$|terminal-log)/i.test(r.path));check("reference/"+k+"/full-origin",/^[0-9a-f]{40}$/.test(r.commit));pin("reference/"+k,B[k],r);}
 for(const [k,m]of Object.entries(I.actual_metadata))pin("metadata/"+k,m.body,m.pin);
 const A=JSON.parse(B.api),D=JSON.parse(B.delta),R=JSON.parse(B.repair),T=JSON.parse(B.adapter),P=JSON.parse(B.dependency),C=JSON.parse(B.chain),S=JSON.parse(B.status),G=JSON.parse(B.donor_report);
 const names=[...B.source.matchAll(/^(?:private )?(?:theorem|def) (\w+)/gm)].map(m=>m[1]),priorNames=[...B.pre_repair_source.matchAll(/^(?:private )?(?:theorem|def) (\w+)/gm)].map(m=>m[1]);
 check("current/source-origin",I.source_commit==="cc963831941011a281140fce350e05352fd4c08a");
 check("current/audit-original-origin",I.audit_commit==="7b0d371e070cbe88b1c4a05195a33489154e3266"&&I.references.audit.commit===I.audit_commit);
 check("current/declaration-names",names.length===42&&eq(names,priorNames));
 pin("delta/current-source",B.source,D.source);pin("delta/original-audit",B.audit,D.audit);
 check("repair/exact-three-frames",R.patches.length===3);
 let f=B.pre_repair_source;
 for(const [i,p]of R.patches.entries()){
  check("repair/forward-unique/"+i,count(f,p.before)===1);f=f.replace(p.before,p.after);
  check("repair/by-cases/"+i,p.after.includes("by_cases hzero : carry (columnSum p L) L = 0")&&p.after.includes("· exact hzero")&&p.after.includes("exact False.elim (growing_"));
  check("repair/69-byte-wrapper/"+i,H(p.after).bytes-H(p.before).bytes===69);
 }
 check("repair/full-forward",f===B.source);
 let inv=B.source;for(const [i,p]of [...R.patches].reverse().entries()){check("repair/inverse-unique/"+i,count(inv,p.after)===1);inv=inv.replace(p.after,p.before);}check("repair/full-inverse",inv===B.pre_repair_source);
 check("repair/total-207-bytes",H(B.source).bytes-H(B.pre_repair_source).bytes===207);
 pin("repair/base-source",B.pre_repair_source,R.base_source);pin("repair/current-source",B.source,R.current_source);
 for(const n of names){
  const d=decl(B.source,n),o=decl(B.pre_repair_source,n);
  check("repair/header-literal/"+n,d.slice(0,d.indexOf(":= by"))===o.slice(0,o.indexOf(":= by")));
  if(!R.patches.some(p=>p.declaration===n))check("repair/unmodified-declaration/"+n,d===o);
 }
 check("prints/predecessor-layer-forward",B.pre_repair_source===B.base_source+T.literal_suffix);
 check("prints/predecessor-layer-inverse",B.pre_repair_source.slice(0,-T.literal_suffix.length)===B.base_source);
 check("prints/current-suffix-literal",B.source.endsWith(T.literal_suffix)&&count(B.source,T.literal_suffix)===1);
 check("prints/layer-qualified",T.layer==="DIAGNOSTIC_ONLY_PREDECESSOR_LAYER"&&T.layer_core===R.base_commit);
 pin("prints/base",B.base_source,T.base_source);pin("prints/pre-repair",B.pre_repair_source,T.current_source);pin("prints/suffix",T.literal_suffix,T.suffix_pin);
 check("prints/suffix-387",H(T.literal_suffix).bytes===387);
 check("imports/foundation-only",eq(B.source.match(/^import .+$/gm),["import P196.Foundations.LychrelDigitSums"]));
 check("imports/no-pending",P.pending_module_imports.length===0&&eq(P.imports,["P196.Foundations.LychrelDigitSums"]));
 check("body/no-known-invalid-tokens",!/(?:by_contra|\bsorry\b|\badmit\b|\bnative_decide\b|two_eleven_growing_second_scalar)/.test(B.source));
 check("body/no-post-rewrite-decide",!/rw \[[^\n]+\]\s*\n\s*decide\b/.test(B.source));
 const donor=P.literal_helper_donor;
 check("donor/exact-origin",donor.commit===I.references.donor_source.commit&&donor.path===I.references.donor_source.path);
 pin("donor/full-source",B.donor_source,donor);
 check("donor/27-complete-templates",donor.declarations.length===27&&D.literal_helper_count===27);
 for(const n of donor.declarations){check("donor/literal/"+n,decl(B.source,n)===decl(B.donor_source,n));pin("donor/declaration-pin/"+n,decl(B.source,n)+"\n",D.literal_helpers[n]);}
 check("donor/genuine-bound",G.reviewed_commit===donor.commit&&G.source.git_blob===H(B.donor_source).git_blob&&G.status==="SOURCE_API_PASS_NATIVE_PENDING"&&G.checks_passed===513);
 check("donor/no-native-upgrade",G.native_acceptance===false);
 check("scope/corrected-a0v1-role",P.mathematical_parent.role.includes("a=0,v=1")&&P.mathematical_parent.role.includes("both b values")&&!P.mathematical_parent.role.includes("excludes a=v=0"));
 check("scope/companion-cut-distinct",P.related_exact_cut.role.includes("companion cut excludes a=v=0"));
 check("api/three-counts",A.endpoints.length===3&&A.full_type_count===3&&A.explicit_imported_types===3);
 const ex=examples(B.audit),bytes=[1023,2918,222],trim=[1017,2912,216];
 check("audit/three-complete-examples",ex.length===3);
 for(let i=0;i<A.endpoints.length;i++){
  const ep=A.endpoints[i],n=ep.split(".").at(-1),t=raw(B.source,n),a=ex[i].type,o=args(t);
  check("api/"+n+"/raw-public",A.raw_public_types[ep]===t);
  check("api/"+n+"/raw-audit",A.raw_expanded_types[ep]===a);
  check("api/"+n+"/trim-public",A.full_public_types[ep]===t.trim());
  check("api/"+n+"/trim-audit",A.full_expanded_types[ep]===a.trim());
  check("api/"+n+"/literal-equality",t===a);
  check("api/"+n+"/raw-bytes",H(t).bytes===bytes[i]);
  check("api/"+n+"/trim-bytes",H(t.trim()).bytes===trim[i]);
  check("api/"+n+"/argument-order",eq(A.argument_order[ep],o)&&o.length===9);
  check("api/"+n+"/explicit-count",A.explicit_argument_counts[ep]===9);
  check("api/"+n+"/complete-audit-call",eq(ex[i].call,[ep,...o]));
  check("api/"+n+"/public-proof-literal",decl(B.source,n)===decl(B.pre_repair_source,n));
 }
 const cmds=A.endpoints.map(x=>"#print axioms "+x);
 check("prints/source-exact",eq(B.source.match(/^#print axioms .+$/gm),cmds));
 check("prints/audit-exact",eq(B.audit.match(/^#print axioms .+$/gm),cmds));
 check("status/uncompiled",S.status==="SOURCE_ONLY_UNCOMPILED"&&S.native_acceptance===false);
 pin("status/source",B.source,S.source);pin("status/audit",B.audit,S.audit);
 const M=JSON.parse(I.actual_metadata["source-meta"].body),diff=JSON.parse(I.actual_metadata["source-diff"].body);
 check("actual/source-identity",M.sha===I.source_commit&&M.tree.sha==="5f41536ad71883893cc4d5ad4dd5d972f769d0f7");
 check("actual/exact-parent",M.parents.length===1&&M.parents[0].sha===R.base_commit);
 for(const k of ["source","dependency","repair","adapter","status","delta"]){const r=I.references[k],f=diff.files.find(x=>x.filename===r.path);check("actual/current-leaf/"+k,!!f&&f.sha===r.git_blob);}
 check("actual/only-six-current-paths",diff.files.length===6&&diff.files.every(x=>x.filename.startsWith(I.prefix+"/")));
 const features={
 "ng_one_zero_six": [
  "(h : NgCell x 1 0 6 a b)",
  "x = 2 ∧ a = 0 ∧ b = 1",
  "rcases haCases with rfl | rfl <;> rcases hbCases with rfl | rfl"
 ],
 "one_after_affine_two_scalar": [
  "(_hback : d = (x+e)/10)",
  "(_hout : (x+c)%10+(2+9*c+d)%10 = 1)",
  "c = 1 ∧ d = 0 ∧ x = 9 ∧ e = 0",
  "rcases hcCases with rfl | rfl",
  "rcases hdCases with rfl | rfl",
  "rcases heCases with rfl | rfl"
 ],
 "two_after_affine_four_impossible": [
  "(_hout : (x+b)%10+(4+9*b+c)%10 = 2) : False",
  "rcases hbCases with rfl | rfl <;> rcases hcCases with rfl | rfl"
 ],
 "one_four_five_one_source_width_nine": [
  "(h0 : p 0 = 10) (h1 : p 1 = 3+9*b)",
  "(h2 : p 2 = 11) (h3 : p 3 = 9)",
  "(hl4 : carry p 4 = 1) (hh4 : carry p (L-4) = 0) : 9 ≤ L",
  "L = 4 ∨ L = 5 ∨ L = 6 ∨ L = 7 ∨ L = 8",
  "change p 0 = p 3 at hs",
  "change p 1 = p 3 at hs",
  "change p 2 = p 3 at hs",
  "ha.2.2.2.2 3 (by decide) (by decide)",
  "change carry p 4 = 0 at hh4"
 ],
 "growing_one_four_five_one_profile": [
  "9 ≤ L ∧ ∃ b : Nat, b ≤ 1",
  "[p 0,p 1,p 2,p 3] = [10,3+9*b,11,9]",
  "[carry p 0,carry p 1,carry p 2,carry p 3,carry p 4] = [0,1,b,1,1]",
  "[1,b,1,0,0]",
  "have hp1 := growing_one_four_second",
  "have hp2 := growing_one_four_five_third",
  "obtain ⟨hc1,hd0,hp3,he0⟩ := one_after_affine_two_scalar",
  "(high_transition p L 3 ha (by omega)) he3.symm",
  "have hL9 := one_four_five_one_source_width_nine",
  "p L (carry p (L-1)) ha hL hb hp0 hp1 hp2eleven hp3 hl4 he0",
  "refine ⟨hL9,carry p (L-1),hb"
 ],
 "growing_two_eight_ten_two_impossible": [
  "have hp1 := growing_eight_second",
  "have hp2 := growing_two_eight_ten_third",
  "exact two_after_affine_four_impossible (p 3)",
  "(carry p (L-2)) (carry p (L-3)) hc hd he3.symm"
 ],
 "nongrowing_nine_fourteen_one_twelve": [
  "p 0 = 4 ∧ p 1 = 17 ∧ p 2 = 0 ∧ p 3 = 6",
  "ng_cell p L 0 0 0 9",
  "ng_cell p L 1 0 1 14",
  "ng_cell p L 2 1 0 1",
  "ng_cell p L 3 0 0 12",
  "hng hl1 hh1 h1",
  "hng hl2 hh2 h2",
  "hng hl3 hh3 h3"
 ],
 "nongrowing_four_seventeen_zero_six": [
  "p 0 = 2 ∧ p 1 = 8 ∧ p 2 = 10 ∧ p 3 = 2",
  "ng_cell p L 0 0 0 4",
  "ng_cell p L 1 0 0 17",
  "ng_cell p L 2 0 1 0",
  "ng_cell p L 3 1 0 6",
  "(ng_one_zero_six (p 3)"
 ],
 "nongrowing_two_eight_ten_two": [
  "p 0 = 1 ∧ p 1 = 4 ∧ p 2 = 5 ∧ p 3 = 1",
  "ng_cell p L 0 0 0 2",
  "ng_cell p L 1 0 0 8",
  "ng_cell p L 2 0 0 10",
  "ng_cell p L 3 0 0 2"
 ],
 "actual196_one_four_five_one_incoming": [
  "have hk := actual_positive_clock k W d hcanon hW",
  "have hpositive := ha.2.1",
  "have hplus : L+1 = W := by simpa only [nextWidth,if_neg hnot] using hnext",
  "growing_one_four_five_one_profile (columnSum p L) L ha hL hg ho0 ho1 ho2 ho3",
  "0 < k ∧ (k-1) < k ∧ 10 ≤ W",
  "9 ≤ L ∧ L+1 = W",
  "∃ b : Nat, b ≤ 1",
  "exact ⟨hk,by omega,by omega,p,L,hcanP,ha,hL9,hplus,hg,hnext,hjoin,b,hb,hpre,hlow,hhigh⟩"
 ],
 "actual196_nine_fourteen_one_twelve_four_predecessors": [
  "4 ≤ k ∧ 10 ≤ W",
  "∃ p q r s : Nat → Nat, ∃ L b : Nat",
  "Canonical (orbit 196 (k-1)) p W",
  "Canonical (orbit 196 (k-2)) q W",
  "Canonical (orbit 196 (k-3)) r W",
  "Canonical (orbit 196 (k-4)) s L",
  "actual_four_seventeen_zero_six_ng_predecessor (k-1) W p hcanP hW hp0 hp1 hp2 hp3",
  "actual_two_eight_ten_two_ng_predecessor (k-2) W q hcanQ hW hq0 hq1 hq2 hq3",
  "actual196_one_four_five_one_incoming (k-3) W r hcanR hW hr0 hr1 hr2 hr3",
  "simpa only [Nat.sub_sub] using hcanQraw",
  "simpa only [Nat.sub_sub] using hcanRraw",
  "simpa only [Nat.sub_sub] using hcanSraw",
  "hjoinP,hjoinQ,hjoinR,hjoinS",
  "hlowP,hhighP,hlowQ,hhighQ,hlowR,hhighR,hlowS,hhighS"
 ],
 "actual196_nine_fourteen_one_twelve_width_lower": [
  "k W d hcanon hW h0 h1 h2 h3).2.1"
 ],
 "actual_nine_fourteen_one_twelve_ng_predecessor": [
  "Canonical (orbit 196 (k-1)) p W",
  "Admissible W (columnSum p W)",
  "∀ i : Nat, i < W → nextColumns (columnSum p W) W i = columnSum d W i",
  "actual_predecessor k W d hk hcanon hW",
  "by_cases hzero : carry (columnSum p L) L = 0",
  "· exact hzero",
  "exact False.elim (growing_",
  "have hLW : L = W := by simpa only [nextWidth,if_pos hng] using hnext",
  "subst L",
  "refine ⟨p,hcanP,ha,hng,hjoin,?_,?_,?_⟩"
 ],
 "actual_four_seventeen_zero_six_ng_predecessor": [
  "Canonical (orbit 196 (k-1)) p W",
  "Admissible W (columnSum p W)",
  "∀ i : Nat, i < W → nextColumns (columnSum p W) W i = columnSum d W i",
  "actual_predecessor k W d hk hcanon hW",
  "by_cases hzero : carry (columnSum p L) L = 0",
  "· exact hzero",
  "exact False.elim (growing_",
  "have hLW : L = W := by simpa only [nextWidth,if_pos hng] using hnext",
  "subst L",
  "refine ⟨p,hcanP,ha,hng,hjoin,?_,?_,?_⟩"
 ],
 "actual_two_eight_ten_two_ng_predecessor": [
  "Canonical (orbit 196 (k-1)) p W",
  "Admissible W (columnSum p W)",
  "∀ i : Nat, i < W → nextColumns (columnSum p W) W i = columnSum d W i",
  "actual_predecessor k W d hk hcanon hW",
  "by_cases hzero : carry (columnSum p L) L = 0",
  "· exact hzero",
  "exact False.elim (growing_",
  "have hLW : L = W := by simpa only [nextWidth,if_pos hng] using hnext",
  "subst L",
  "refine ⟨p,hcanP,ha,hng,hjoin,?_,?_,?_⟩"
 ]
};
 for(const [n,items]of Object.entries(features))for(const [i,t]of items.entries())check('mathematical-source/'+n+'/'+i,decl(B.source,n).includes(t));

 const AM=JSON.parse(I.actual_metadata["audit-meta"]?.body||I.actual_metadata["base-meta"].body),AD=JSON.parse(I.actual_metadata["audit-diff"].body);
 check("actual/original-audit-commit",AM.sha===I.audit_commit);
 const AL=AD.files.find(x=>x.filename===I.references.audit.path);
 check("actual/original-audit-leaf",!!AL&&AL.sha===I.references.audit.git_blob);

 const author=JSON.parse(B[I.module.endsWith(".NineFourteenOneThreeObstruction")?"author_cut_report":"author_port_report"]),AC=JSON.parse(B.author_checks),AR=JSON.parse(B.author_receipt),AI=JSON.parse(B.author_inputs),packet=AI.packets[I.module.endsWith(".NineFourteenOneThreeObstruction")?"cut":"port"];
 check("author/actual-current-source-authority",author.reviewed_commit===I.source_commit&&author.source_origin===I.source_commit&&author.source.commit===I.source_commit&&author.source.path===I.references.source.path);
 check("author/actual-original-audit-authority",author.audit_origin===I.audit_commit&&author.audit.commit===I.audit_commit&&author.audit.path===I.references.audit.path);
 pin("author/report-source",B.source,author.source);pin("author/report-audit",B.audit,author.audit);
 for(const k of ["endpoints","full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])check("author/exact-api/"+k,eq(author[k],A[k]));
 check("author/full-input-source",packet.source===B.source&&packet.audit===B.audit);
 check("author/full-input-identity",packet.source_origin.commit===I.source_commit&&packet.audit_origin.commit===I.audit_commit&&packet.core.sha===I.source_commit);
 check("author/shared147-attributed",author.checks_passed===147&&author.checks_failed===0&&AC.checks_passed===147&&AC.checks_failed===0&&author.check_count_scope.includes("do not sum"));
 check("author/initial-observer-disclosed",JSON.parse(B.author_initial_checks).checks_failed===1&&JSON.parse(B.author_correction).kind==="AUTHOR_CHECKER_ONLY"&&JSON.parse(B.author_correction).source_or_api_changed===false);
 check("author/receipt-shared147",AR.checks_passed===147&&AR.returned_checks_passed===147&&AR.checks_failed===0&&AR.returned_checks_failed===0);
 check("author/receipt-author-origin",AR.author_commit===I.author_commit);
 check("author/receipt-current-source",Object.values(AR.source_cores).includes(I.source_commit));
 for(const r of AR.whole_files){
  const hit=Object.entries(I.references).find(([,q])=>q.path===r.path);
  check("author/whole-receipt-path/"+r.path,!!hit&&r.complete===true);
  if(hit)pin("author/whole-returned/"+hit[0],B[hit[0]],r);
 }
 check("author/whole-nine",AR.whole_files.length===9);
 check("author/sealed-source-literal",B.author_final_source===B.source);
 check("author/sealed-audit-literal",B.author_final_audit===B.audit);
 const aM=JSON.parse(I.actual_metadata["author-meta"].body),fM=JSON.parse(I.actual_metadata["final-meta"].body),aD=JSON.parse(I.actual_metadata["author-diff"].body),fD=JSON.parse(I.actual_metadata["final-diff"].body);
 check("author/actual-commit",aM.sha===I.author_commit&&fM.sha===I.author_final);
 check("author/receipt-only-parent",fM.parents.length===1&&fM.parents[0].sha===I.author_commit);
 check("author/exact-nine-adds",aD.files.length===9&&aD.files.every(x=>x.status==="added"));
 check("author/exact-receipt-add",fD.files.length===1&&fD.files[0].status==="added"&&fD.files[0].filename===I.references.author_receipt.path&&fD.files[0].sha===I.references.author_receipt.git_blob);
 for(const r of AR.whole_files){const z=aD.files.find(x=>x.filename===r.path);check("author/actual-leaf/"+r.path,!!z&&z.sha===r.git_blob);}

 return {schema:"p196-nine-fourteen-one-twelve-whole-independent-checks-v1",checks_passed:rows.filter(x=>x.passed).length,checks_failed:rows.filter(x=>!x.passed).length,checks:rows};
}

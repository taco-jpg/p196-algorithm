"use strict";
function run(I){
 const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob}")();
 const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
 const checks=[],check=(id,ok,detail)=>{checks.push({id,pass:!!ok,detail});if(!ok)throw Error(id);};
 const eq=(id,x,y)=>check(id,JSON.stringify(x)===JSON.stringify(y),{actual:x,expected:y});
 eq("hash-helper",pin(I.hash_helper).git_blob,"5e84fe58ecc2e476d239fe26eac9ef875b18a884");
 for(const name of ["foundation","source","audit"]){
  const b=I[name];eq(name+"-complete-pin",pin(b.content),{bytes:b.bytes,sha256:b.sha256,git_blob:b.git_blob});
 }
 eq("Foundation-source",I.foundation.git_blob,"8a865176625283648a8a20dd2411ed77670eb0a2");
 eq("prior-one-zero-witness",pin(I.prior_candidate.content),{bytes:I.prior_candidate.bytes,sha256:I.prior_candidate.sha256,git_blob:I.prior_candidate.git_blob});
 eq("prior-witness-locator",I.prior_candidate.git_blob,"9aafec2d2c05d19194327f1b6fb9a9382ceb01c2");
 const s=I.source.content,a=I.audit.content,f=I.foundation.content,M=I.metadata;
 const publicNames=["nongrowing_six_to_thirteen_forces_next_upper_nine","nongrowing_six_with_eighteen_forces_fourteen"];
 const common=["h","W","hh","hW","hNG","hThird","hFourth"];
 const names=[common.concat(["hNext"]),common.concat(["hFifth"])];
 const headers=[
  "theorem nongrowing_six_to_thirteen_forces_next_upper_nine\n    (h : Nat → Nat) (W : Nat) (hh : Admissible W h)\n    (hW : 6≤W) (hNG : carry h W=0)\n    (hThird : h 3=16) (hFourth : h 4=6)\n    (hNext : nextColumns h W 4=13) :\n    h 5≤9 ∧ carry h (W-5)=0 ∧ carry h 4=1",
  "theorem nongrowing_six_with_eighteen_forces_fourteen\n    (h : Nat → Nat) (W : Nat) (hh : Admissible W h)\n    (hW : 6≤W) (hNG : carry h W=0)\n    (hThird : h 3=16) (hFourth : h 4=6)\n    (hFifth : h 5=18) :\n    nextColumns h W 4=14"];
 eq("module",M.module,"P196.Direct196Nongrowth.NongrowingSixThirteenPrefix");
 eq("metadata-status",M.status,"SOURCE_ONLY_UNCOMPILED_CANDIDATE");
 eq("full-public-count",M.full_endpoint_count,2);
 eq("full-public-argument-counts",M.public_argument_counts,[8,8]);
 eq("literal-imports",[...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums"]);
 eq("only-two-public-theorems",(s.match(/^theorem /gm)||[]).length,2);
 eq("only-two-private-helpers",(s.match(/^private theorem /gm)||[]).length,2);
 eq("complete-audit-examples",(a.match(/^example/gm)||[]).length,2);
 eq("complete-audit-axiom-queries",(a.match(/^#print axioms/gm)||[]).length,2);
 for(const [label,text] of [["source",s],["audit",a]]){
  for(const opt of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])check(label+"-option-"+opt,text.includes("set_option "+opt),opt);
  check(label+"-required-scope",text.includes("open DecimalDigits FoldedDecimal"),"Actual imported namespaces.");
 }
 check("no-proof-hole-custom-axiom-native",!/\b(sorry|admit|axiom|native_decide|unsafe|partial|by_contra)\b/.test(s),"No custom admission or unsupported tactic.");
 check("no-resource-or-linter-bypass",!/(maxHeartbeats\s+0|warningAsError\s+false|linter\.)/.test(s),"Original strict settings remain available.");
 for(let i=0;i<2;i++){
  const n=publicNames[i],h=headers[i],ah=h.replace("theorem "+n,"example");
  check("exact-public-header-"+i,s.includes(h+" := by"),h);
  eq("metadata-public-header-"+i,M.endpoints[i].complete_public_header,h);
  eq("metadata-argument-list-"+i,M.endpoints[i].argument_names,names[i]);
  check("literal-full-audit-"+i,a.includes(ah+" := by"),ah);
  eq("metadata-full-audit-"+i,M.endpoints[i].complete_literal_audit_type,ah);
  check("audit-exact-eight-argument-call-"+i,a.includes("exact "+M.module+"."+n+" "+names[i].join(" ")),names[i]);
  check("axiom-query-"+i,a.includes("#print axioms "+M.module+"."+n),n);
 }
 const apiSnippets=[
  "def carry (q : Nat → Nat) : Nat → Nat\n  | 0 => 0\n  | i + 1 => (q i + carry q i) / 10",
  "theorem carry_bounded (q : Nat → Nat) (L : Nat)\n    (hq : ∀ i, i < L → q i ≤ 18) :\n    ∀ i, i ≤ L → carry q i ≤ 1",
  "def Admissible (L : Nat) (q : Nat → Nat) : Prop :=\n  0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧\n  (∀ i, i < L → q i = q (L - 1 - i)) ∧\n  (∀ i, i < L → i = L - 1 - i → q i % 2 = 0)",
  "theorem folded_emission_no_overflow (q : Nat → Nat) (L i : Nat)\n    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j))\n    (hc : carry q L = 0) :\n    nextColumns q L i =\n      (q i + carry q i) % 10 + (q i + carry q (L - 1 - i)) % 10"];
 apiSnippets.forEach((x,i)=>check("exact-Foundation-API-"+i,f.includes(x),x));
 const emissionAt=f.indexOf(apiSnippets[3]);
 check("emission-FoldedDecimal-namespace",
  f.lastIndexOf("namespace FoldedDecimal",emissionAt)>f.lastIndexOf("end FoldedDecimal",emissionAt),
  "FoldedDecimal.folded_emission_no_overflow");
 const expectedSpans=[
  "carry_bounded h W hh.2.2.1 3 (by omega)",
  "change (h 3+carry h 3)/10=1",
  "have hIndex : W-1-5=W-6 := by omega",
  "have hSucc : W-6+1=W-5 := by omega",
  "have hSym := hh.2.2.2.1 5 (by omega)",
  "congrArg (carry h) hSucc.symm",
  "_=(h (W-6)+carry h (W-6))/10 := rfl",
  "_=(h 5+carry h (W-6))/10 := by rw [←hSym]",
  "carry_bounded h W hh.2.2.1 (W-5) (Nat.sub_le _ _)",
  "folded_emission_no_overflow h W 4 (by omega) hh.2.2.2.1 hNG",
  "rw [hFourth,hLow,hIndex,hNext] at hEmit",
  "have hBackZero : carry h (W-5)=0 := by omega",
  "have hUpper : h 5≤9 := by omega",
  "exact ⟨hUpper,hBackZero,hLow⟩",
  "carry_bounded h W hh.2.2.1 (W-6) (Nat.sub_le _ _)",
  "rw [hFifth] at hBack",
  "have hBackOne : carry h (W-5)=1 := by omega",
  "rw [hFourth,hLow,hIndex,hBackOne] at hEmit",
  "exact hEmit"];
 expectedSpans.forEach((x,i)=>check("actual-proof-composition-"+i,s.includes(x),x));
 // Interval algebra, not a carry-assignment census.
 eq("sixteen-plus-bit-quotient-interval",[Math.floor(16/10),Math.floor(17/10)],[1,1]);
 eq("eighteen-plus-bit-quotient-interval",[Math.floor(18/10),Math.floor(19/10)],[1,1]);
 check("six-plus-bit-has-no-wrap",6>=0&&7<10,{interval:[6,7],base:10});
 eq("first-emitted-digit",7%10,7);
 eq("next-row-affine-constant",7+6,13);
 eq("zero-quotient-upper-end",10*0+9,9);
 eq("both-one-emissions",7+7,14);
 const candidate=JSON.parse(I.prior_candidate.content);
 const hd=candidate.rows[0].digits.slice(),W=hd.length;
 eq("single-new-diagnostic-width",W,25);
 hd[5]=9;hd[W-1-5]=9;
 const n=hd.reduce((x,d,i)=>x+BigInt(d)*10n**BigInt(i),0n);
 const reverse=n=>{let r=0n;while(n){r=10n*r+n%10n;n/=10n;}return r;};
 eq("diagnostic-independent-reversal",reverse(n).toString(),BigInt(n.toString().split("").reverse().join("")).toString());
 const gn=n+reverse(n),gd=gn.toString().split("").reverse().map(Number);
 const hw=hd.map((x,i)=>x+hd[W-1-i]),gw=gd.map((x,i)=>x+gd[gd.length-1-i]);
 const hc=[0];for(let i=0;i<W;i++)hc.push(Math.floor((hw[i]+hc[i])/10));
 const diag={schema:"p196-H5-eighteen-forward-prefix-collision-draft-v1",new_H:n.toString(),new_G:gn.toString(),H_first6:hw.slice(0,6),G_first5:gw.slice(0,5),H_width:W,H_overflow:hc[W],actual_H_low4:hc[4],actual_H_reflected_inner4:hc[W-5],retained_required_G4:13,actual_G4:gw[4],qualification:"Single new diagnostic only; analytic universal derivation pending source. No backward-chain or actual196 claim."};
 eq("complete-single-diagnostic-reproduction",diag,I.actual_new_diagnostic);
 eq("diagnostic-preserved-first-five",hw.slice(0,5),candidate.rows[0].q.slice(0,5));
 eq("diagnostic-H5-eighteen",hw[5],18);
 eq("diagnostic-nongrowth",hc[W],0);
 eq("diagnostic-actual-low-and-back",[hc[4],hc[W-5]],[1,1]);
 eq("diagnostic-forced-G4",gw[4],14);
 check("diagnostic-retained-G4-collision",gw[4]!==13,{required:13,actual:gw[4]});
 check("backward-result-not-promoted",I.reported_root_context.status.includes("not proved or admitted"),I.reported_root_context.status);
 const findings=[
  "The universal forward domain uses only Admissible W h, width>=6, nongrowth, H3=16, H4=6 and the stated G4 output.",
  "The whole retained prefix [4,14,2,16,6] supplies the two needed input projections; no extra actual premise is introduced.",
  "The actual low carry at4 equals1 because H3=16 and the preceding carry is a bit.",
  "Admissible symmetry and exact Nat index equalities express the reflected carry as floor((H5+inner)/10).",
  "Accepted folded nongrowth emission gives G4=(6+1)%10+(6+back)%10=13+back.",
  "The retained G4=13 therefore forces reflected back0, hence H5+inner<=9 and H5<=9.",
  "The companion H5=18 case forces reflected back1 and hence G4=14.",
  "All required index rooms follow from width>=6; no center or selected-Q assumption is used.",
  "The one changed numeric diagnostic preserves H first5 but changes G4 to14 exactly as the universal proof predicts.",
  "Root's backward H5=18 result is separate preliminary provenance; this packet neither proves nor admits that result.",
  "Both complete full8 statements and literal audits are retained; the new source remains uncompiled, with no search, native, provider, or ref action."
 ];
 const report={schema:"p196-H5-forward-bound-author-data-review-v1",status:"PASS_SOURCE_DATA_NATIVE_PENDING",
  checks_passed:checks.length,checks_failed:0,findings_count:findings.length,findings,checks,
  source:I.metadata.source,audit:I.metadata.audit,full_endpoints:2,argument_counts:[8,8],
  precise_scope:"Forward nongrowing H→G only. No backward family exclusion or actual196 occurrence theorem.",
  symbolic_chain:{low4:"1",reflected:"floor((H5+inner)/10)",output:"13+back",when_output13:"back=0; H5<=9",when_H5_18:"back=1; output14"},
  new_numeric_diagnostic:diag,execution:{kind:"Cloud JavaScript source/DATA checks",native:0,host:0,provider_originals:0,refs:0,carry_assignment_search:0}};
 return{report,report_text:JSON.stringify(report,null,2)+"\n"};
}
if(typeof module!=="undefined")module.exports={run};

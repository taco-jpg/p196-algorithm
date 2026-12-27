function reviewSixThirteenNine(i,U,G,P){
const C=[],c=(name,pass)=>C.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=s=>{const b=U.utf8encode(s);return{bytes:b.length,sha256:U.sha256(b),git_blob:G(b,U)};};
const module="P196.Actual196NongrowthAdjacency.SixThirteenNineIncomingProfile",short="actual196_six_thirteen_nine_incoming_profile",endpoint=module+"."+short,pair="a92fc7218a32d05c1b81b0718d1121f30ffd866d";
c("actual pair and sole predecessor",i.pair.sha===pair&&i.pair.tree.sha==="b594fe6b55e6055d0c7d9d0353d08408686d48ae"&&eq(i.pair.parents.map(x=>x.sha),["947da44262196901613c54130799e345077ef4d8"]));
for(const n of ["source","audit","donor_main","donor_affine","donor_result"]){const x=i.files[n],p=pin(x.content);c("complete pinned text "+n,p.bytes===x.pin.bytes&&p.sha256===x.pin.sha256&&p.git_blob===x.pin.git_blob&&x.sha===x.pin.git_blob);}
c("exact two source additions",i.delta.changes.length===2&&i.delta.changes.every(x=>!x.old&&["sources/SixThirteenNineIncomingProfile.lean.txt","sources/ImportedAudit.lean.txt"].some(p=>x.path===i.prefix+"/"+p)));
const s=i.files.source.content,a=i.files.audit.content,ds=P.declarations(s),pub=ds.filter(x=>!x.private),ae=P.auditExamples(a);
c("Foundation-only direct import",eq([...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums"]));
c("exact public namespace",eq([...s.matchAll(/^namespace (.+)$/gm)].map(x=>x[1]),[module])&&eq([...s.matchAll(/^end (.+)$/gm)].map(x=>x[1]),[module]));
c("one public theorem",pub.length===1&&pub[0].name===short&&pub[0].kind==="theorem");
c("exact standalone audit import",eq([...a.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[module]));
for(const[n,text]of [["source",s],["audit",a]]){
c(n+" explicit namespaces",text.includes("open DecimalDigits FoldedDecimal Lychrel196\n"));
c(n+" strict elaboration settings",text.includes("set_option autoImplicit false\n")&&text.includes("set_option Elab.async false\n"));
c(n+" no proof placeholders or new axioms",!/\b(sorry|admit|native_decide|unsafe)\b|^axiom\b|^opaque\b/m.test(text));
c(n+" exact axiom endpoint",eq([...text.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[endpoint]));
}
const raw=pub[0].raw_type,trim=raw.trim(),args=P.explicitArguments(raw);
c("full expanded audit exact raw type",ae.length===1&&ae[0].raw_type===raw);
c("raw1495 trimmed1489 bytes",pin(raw).bytes===1495&&pin(trim).bytes===1489);
c("exact nine caller arguments",eq(args,["k","W","d","hk","hcanon","hW","h0","h1","h2"]));
c("audit exact direct endpoint application",ae[0].body.trim()==="by\n  exact "+endpoint+" "+args.join(" "));
c("same actual canonical predecessor",raw.includes("Canonical (orbit 196 (k-1)) r L")&&raw.includes("nextWidth (columnSum r L) L = W")&&raw.includes("nextColumns (columnSum r L) L i = columnSum d W i"));
c("actual current row and positive clock remain callers",raw.includes("(hk : 0 < k)")&&raw.includes("(hcanon : Canonical (orbit 196 k) d W)")&&raw.includes("(hW : 4 ≤ W)"));
c("same predecessor precedes both branches",raw.indexOf("∃ (r : Nat → Nat) (L : Nat)")<raw.indexOf("((carry (columnSum r L) L = 0")&&(raw.match(/∃ \(r : Nat → Nat\)/g)||[]).length===1);

c("NG wrap included",raw.includes("[3,6,9+5*z]")&&raw.includes("[0,0,0,z]")&&raw.includes("[0,0,1,1]")&&raw.includes("(L = 6 → z = 1)"));
c("G full correlated affine and cut data",raw.includes("[15,7+9*b,2+9*c]")&&raw.includes("[0,1,b,c]")&&raw.includes("[1,b,c,t]")&&raw.includes("(L = 5 → c = 0 ∧ t = b)")&&raw.includes("(L = 6 → t = c)"));
c("required positive widths retained",raw.includes("6 ≤ W ∧")&&raw.includes("Admissible L (columnSum r L) ∧ 5 ≤ L")&&raw.includes("L = W")&&raw.includes("L+1 = W"));
const main=P.declarations(i.files.donor_main.content),aff=P.declarations(i.files.donor_affine.content),names=["NgCell","ng_cell","GrowingHead","growing_head","growing_emission","same_canonical_columns","actual_predecessor","high_transition","growing_head_small","ng_zero_zero","ng_zero_one_nine","affine_low_carry"];
for(const name of names){const own=ds.find(x=>x.name===name),donor=(name==="affine_low_carry"?aff:main).find(x=>x.name===name);c("literal accepted declaration "+name,own?.private===true&&donor?.private===true&&own.whole===donor.whole);}
c("exact new private obligations",eq(ds.filter(x=>x.private&&!names.includes(x.name)).map(x=>x.name),["growing_six_thirteen_second_scalar","growing_six_thirteen_nine_third_scalar","incoming_six_thirteen_nine_ng","incoming_six_thirteen_nine_g"]));
const r=JSON.parse(i.files.donor_result.content);
c("saved original result authenticated without parser replay",r.status==="TRANSCRIPT_VALID_FULL_NATIVE_RESULT"&&r.checks_passed===531&&r.checks_failed===0&&r.transcript_valid===true&&r.full_cohort_native_acceptance===true);
c("saved original exact identity",eq(r.identity,{head:"e85edc08c3d53786d1a8d8bfe6e9f0383862a930",run_id:52008764955,job_id:160805931608,run_attempt:1}));
for(const[name,file,stage]of [["SixteenNineNineFivePredecessorProfile","donor_main","02"],["OneSevenSixCarryPortIncomingProfile","donor_affine","01"]]){
const m="P196.Actual196NongrowthAdjacency."+name,x=r.accepted.find(x=>x.module===m),p=i.files[file].pin;
c("selected accepted source "+name,x?.status==="STANDALONE_ACCEPTED_MODULE"&&x.source_bytes===p.bytes&&x.source_sha256===p.sha256);
c("selected exact three PASS stages "+name,eq(x.stage_receipts.map(y=>[y.name,y.status]),[["compile","PASS"],["replay","PASS"],["audit","PASS"]].map(([n,status])=>[stage+"-"+n,status])));
c("selected official checker and no old rebuild "+name,x.checker.sha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"&&x.old_module_builds===0&&x.old_module_replays===0);
}
c("NG small-width actual cut collisions preserved",s.includes("have hnot5 : L ≠ 5")&&s.includes("have hcut : carry (columnSum r L) 2 = 1")&&s.includes("hl2.symm.trans hcut")&&s.includes("have hcorner : L = 6 → z = 1"));
c("G small-width reflection and center parity preserved",s.includes("rw [hi,hp1,hp2] at hs")&&s.includes("columnSum r L 2 = r 2 + r 2")&&s.includes("have hc0 : c = 0 := by omega")&&s.includes("hcut.symm.trans hl2")&&s.includes("hcut.symm.trans hl3"));
c("no source-side native decision or enumeration",!/\bnative_decide\b|#eval\b|^set_option\s+.*trust/m.test(s)&&i.scalar_diagnostic_runs===0&&i.native_runs===0&&i.old_proof_replays===0);
return{schema:"p196-six-thirteen-nine-root-source-review-checks-v1",checks:C,checks_passed:C.filter(x=>x.pass).length,checks_failed:C.filter(x=>!x.pass).length,blockers:C.filter(x=>!x.pass).map(x=>x.name),module,endpoint,raw_type:raw,full_type:trim,argument_order:args,raw_type_pin:pin(raw),trimmed_type_pin:pin(trim),native_acceptance:false,lean_parse_verified:false};
}

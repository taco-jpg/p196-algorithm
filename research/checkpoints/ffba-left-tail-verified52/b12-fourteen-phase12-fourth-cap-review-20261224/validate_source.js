function validate(s,parent,packet,rows,support,tuples,H){
const checks=[],c=(id,ok,detail)=>checks.push({id,pass:!!ok,detail}),I=H.inspectLeanSource;
const si=I(s),pi=I(parent),old="UniformCapLeftTailDynamics.returning_phase10_twelve_one_fourteen_late_second",now="UniformCapLeftTailDynamics.returning_phase10_twelve_one_fourteen_phase12_fourth";
c("source-sha",H.sha256(s)==="b7f999b6af7b37fa04bce08df809ab8cd846c1f429fe453dd3b99648a7e57461");
c("source-9084-bytes",H.utf8(s).length===9084);c("two-public-audits",si.audits.length===2);c("three-headers",Object.keys(si.declarations).length===3);
c("one-current-parent-import",JSON.stringify(si.imports)===JSON.stringify(["P196.UniformCapLeftTailDynamics.RootEightThirteenTwelveFourteenLateSecond"]));
c("current-parent-sha",H.sha256(parent)==="e32a85f2c3590bd6b2768bc9d0e5b1ec64477bdaebf50e27991824ecd1225020");
const prefix=pi.declarations[old].header.replace("returning_phase10_twelve_one_fourteen_late_second","returning_phase10_twelve_one_fourteen_phase12_fourth").replace(/\s*:=\s*$/,"");
c("complete-72-field-header-prefix",si.declarations[now].header.startsWith(prefix));
const a=s.indexOf("  obtain ⟨hold,"),b=s.indexOf("⟩ :=\n    returning_phase10_twelve_one_fourteen_late_second",a);
const names=s.slice(a+10,b).replace(/\s/g,"").split(",");
const pr=parent.lastIndexOf("  exact ⟨"),oldNames=parent.slice(pr+9,parent.indexOf("⟩",pr)).replace(/\s/g,"").split(",");
const sr=s.lastIndexOf("  exact ⟨"),newNames=s.slice(sr+9,s.indexOf("⟩",sr)).replace(/\s/g,"").split(",");
c("same-72-obtained-fields",names.length===72&&JSON.stringify(names)===JSON.stringify(oldNames));
c("same-73-returned-fields",newNames.length===73&&JSON.stringify(newNames.slice(0,-1))===JSON.stringify(oldNames)&&newNames[72]==="hfourth");
for(const r of rows){c("actual-file-sha:"+r.path,H.sha256(packet[r.path])===r.source_sha256);c("actual-file-size:"+r.path,H.utf8(packet[r.path]).length===r.actual_size);}
for(const t of tuples){const path="support/"+t.module.split(".").pop()+".lean";c("accepted-source:"+t.module,H.sha256(support[path])===t.source_sha256,t.object_sha256);c("accepted-imports:"+t.module,JSON.stringify(I(support[path]).imports)===JSON.stringify(t.imports));}
c("full-parent-review-adopted",H.sha256(support["adopted_reviews/late_second_cap_review.json"])==="479576e1a80a7e0b3df36c827dbc09ec4afc44d8aeced622be47a8866eb6e29e");
for(const text of ["(hT : bounded T) (hW : bounded W)","(h11 : T.headD 0=11)","(hnext : T.tail.headD 0=11 ∨ T.tail.headD 0=12)","(hTr : exitCarry T.tail.reverse 1=1)","(hWword : W=N152CarrySeparation.NeutralRunInverse.aligned T 1 1)","(hVword : V=phase12Prefix (0::4::W))","have hw : 3≤w ∧ w≤6","let c := exitCarry P.reverse 1","have hWcons : W=4::w::K","exitCarry (w::K).reverse 0≤1","returning_phase12_two_fourteen_prefix Q h (0::4::W) hrow12'","T W (Q 13) hT hW hold14.2.2.2.2.2.1 hlate14.2.2.2.1","hlate14.2.2.1 rfl h13"])c("bound-contract:"+text,s.includes(text));
c("nil-T-boundary",s.includes("| nil => simp at h11"));c("singleton-T-boundary",s.includes("| nil => simp at hnext"));
c("same-original-Q-R-z-V-B",s.includes("returning_phase10_twelve_one_fourteen_late_second\n      Q h R z hz hrow10 V B htrace"));
c("bounded-actual-W-tail",s.includes("exact List.mem_cons_of_mem 4 hx"));
c("phase12-fourth-whole-word",s.includes("(phase12Prefix (0::4::4::w::K)).tail.tail.tail.headD 0="));
c("unchanged-fixed-resource-limit",s.includes("set_option maxHeartbeats 4000000"));
c("no-proof-placeholder",!/\b(sorry|admit|axiom|native_decide|by_contra)\b/.test(s));
c("no-simp-procedure-in-rw",!/\b(?:rw|rewrite)\s*\[[^\]\n]*Nat\.reduce(?:Mod|Div|Eq|Add)/.test(s));
c("Accounting-namespace-open",s.includes("open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge"));
return{status:checks.every(x=>x.pass)?"PASS_V8_TEXT_HASH_API":"FAIL",check_count:checks.length,checks,compiler_calls:0,proof_calls:0,intake_calls:0,accepted_replays:0};
}
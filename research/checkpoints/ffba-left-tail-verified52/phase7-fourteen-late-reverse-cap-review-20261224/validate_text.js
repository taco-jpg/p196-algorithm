function validate(P,H){
const checks=[],ck=(name,passed)=>checks.push({name,passed:!!passed}),f=P.files,x=P.extra,s=f["RootEightThirteenTwelveFourteenLateReverse.lean"],p=f["support/parent_cc9.lean.txt"],o=f["support/phase8_residual_cons_origin.lean.txt"];
const m=JSON.parse(f["manifest.json"]),r=JSON.parse(f["author_report.json"]),heads=JSON.parse(f["endpoint_headers.json"]),core=JSON.parse(f["support/accepted501_core.json"]),si=H.inspectLeanSource(s),pi=H.inspectLeanSource(p),oi=H.inspectLeanSource(o);
ck("Exactly12 original files",Object.keys(f).length===12);
for(const z of P.readbacks)ck("Original file "+z.path,H.sha256(f[z.path])===z.sha256&&H.utf8(f[z.path]).length===z.bytes);
for(const z of m.files)ck("Manifest identity "+z.path,H.sha256(f[z.path])===z.sha256&&H.utf8(f[z.path]).length===z.bytes);
for(const z of P.extra_bindings)ck("Additional exact API source "+z.path,H.sha256(x[z.path])===z.sha256&&H.utf8(x[z.path]).length===z.bytes);
ck("Original source pin",H.sha256(s)===r.source_sha256&&r.source_sha256==="323da311e3845f7a2e71d3df0b8ccac5f8f84f4cc367c2b53ff1322cd67c876e"&&H.utf8(s).length===12993);
ck("Exact accepted501 core",core.pairs.length===501&&H.sha256(f["support/accepted501_core.json"])==="794da0de6b5bf1c1d96c03126efac2d193aa9aa392c320143209a982d6a61f77");
ck("Accepted third-state source tuple",core.pairs.some(z=>z.module==="P196.UniformCapLeftTailDynamics.RootEightPhaseTenTwoFourPrefix"&&z.source_sha256===H.sha256(f["support/accepted_third_state.lean.txt"])&&z.object_sha256==="51c376ff5f2d67879802e956e707b43b906236ae66fd59f584157567e7b6723c"));
for(const z of P.extra_bindings.filter(z=>z.accepted_tuple)){const c=core.pairs.find(c=>c.module===z.accepted_tuple.module);ck("Accepted source/object/import tuple "+z.path,c&&c.source_sha256===z.sha256&&c.object_sha256===z.accepted_tuple.object_sha256&&JSON.stringify(c.imports)===JSON.stringify(z.accepted_tuple.imports));}
const pr=JSON.parse(f["support/parent_review.json"]);
ck("Exact parent cc9 review",H.sha256(f["support/parent_review.json"])==="7ff817f8eeb58b5dbc915cfb2fc68dab10c62eb6725223132df946a0bc45f7db"&&pr.source_sha256===H.sha256(p)&&pr.status==="PASS_STATIC_SOURCE_MATHEMATICS_AND_API");
ck("Seven linked prior review exact",H.sha256(x["seven_linked_cap_review.json"])==="97b313503b1b7427dc89463af2ce2ce80dcb22a151c8f330cc42de1de4a56ebc");
ck("Unique-front prior review exact",H.sha256(x["unique_front_cap_review.json"])==="c27e255a4121c3dd60b416bc55d04b3c6dbda671ec74d51001b8adf77b7bc841");
ck("Four theorem declarations, three endpoint audits",Object.keys(si.declarations).length===4&&si.audits.length===3&&heads.length===3);

for(const z of heads){const item=Object.entries(si.declarations).find(([n])=>n.split(".").at(-1)===z.name);ck("Full endpoint header "+z.name,item&&z.header===item[1].header.replace(/ :=$/,""));}
const oldName="UniformCapLeftTailDynamics.returning_phase10_twelve_one_late_head_correlations",newName="UniformCapLeftTailDynamics.returning_phase10_twelve_one_fourteen_late_reverse";
const oh=pi.declarations[oldName].header,nh=si.declarations[newName].header;
ck("Exact parent header prefix",nh.startsWith(oh.replace("returning_phase10_twelve_one_late_head_correlations","returning_phase10_twelve_one_fourteen_late_reverse").replace(/ :=$/,"")+" ∧"));
function fields(t){const i=t.lastIndexOf("  exact ⟨hold,");return t.slice(i+9,t.indexOf("⟩",i)).replace(/\s/g,"").split(",");}
const pf=fields(p),sf=fields(s),ob=s.match(/obtain ⟨hold,([\s\S]*?)⟩ :=\n    returning_phase10_twelve_one_late_head_correlations/),of=ob?("hold,"+ob[1]).replace(/\s/g,"").split(","):[];
ck("Seventy parent fields obtained exactly",pf.length===70&&JSON.stringify(pf)===JSON.stringify(of));
ck("Seventy parent fields returned exactly",sf.length===71&&JSON.stringify(sf.slice(0,70))===JSON.stringify(pf));
ck("Only one conditional appended",JSON.stringify(sf.slice(70))===JSON.stringify(["hfourteen"]));
ck("Parent physical producer called once",(s.match(/returning_phase10_twelve_one_late_head_correlations\n      Q h R z hz hrow10 V B htrace/g)||[]).length===1);
const con=oi.declarations["UniformCapLeftTailDynamics.NeutralSixteenEarlierFront.phase8_residual_cons"].header;
ck("Exact four-argument private cons header",con==="private theorem phase8_residual_cons (L : List Nat) (m k x : Nat) :\n    phase8Residual (m::L) k x=\n      ((m+k)%10+(x+exitCarry (m::L).reverse 0)%10)::\n        phase8Residual L ((m+k)/10) m :=");
ck("Correct private-name origin and complete arguments",s.includes("P196.UniformCapLeftTailDynamics.RootEightNeutralSixteenEarlierFront")&&s.includes("UniformCapLeftTailDynamics.NeutralSixteenEarlierFront.phase8_residual_cons")&&s.includes("ffba_fourteen_late_phase8_cons G 9 0 6"));
ck("Private-name support imported transitively",oi.imports.includes("Lean.PrivateName"));
ck("Exact residual definition with appended8",f["support/phase8_residual_definition.lean.txt"].includes("List.zipWith (·+·) (digits E k++[8+exitCarry E k])\n    ((x+exitCarry E.reverse 0)%10::(digits E.reverse 0).reverse)"));

ck("Actual H and G reverse inlet0 guards retained",s.includes("hHr : exitCarry H.reverse 0=0")&&s.includes("hGr : exitCarry G.reverse 0=0"));
ck("Complete aligned terminal8 word retained",s.includes("let G := N152CarrySeparation.NeutralRunInverse.aligned H 1 0++[8]"));
ck("Neutral9 peel retains genuine low0",s.includes("15::phase8Residual G 0 9=D++[16]")&&s.includes("hrest : phase8Residual G 0 9=L++[16]"));
ck("Source-F nil explicitly handled",s.includes("| nil => simp at hF14"));
ck("H nil retains terminal8",s.includes("| nil => simp [N152CarrySeparation.NeutralRunInverse.aligned,digits,exitCarry]"));
ck("D nil uses exact fifteen/sixteen heads",s.includes("congrArg (fun L : List Nat => L.headD 0) hpeel")&&s.includes("List.nil_append,List.headD_cons"));
ck("G nil rejected by actual positive head",s.includes("[hGword,List.headD_nil] at hGlow"));
ck("D tail nonempty from complete lengths",s.includes("hsize : (phase8Residual G 0 9).length=G.length+1")&&s.includes("congrArg List.length hrest")&&s.includes("rw [hsize,hnil,hGword] at hlen"));
ck("Actual second head from complete residual",s.includes("hj : j=g+9")&&s.includes("congrArg (fun W : List Nat => W.headD 0) hrest"));
ck("D-tail reverse bound uses actual bounded tail",s.includes("exit_bound (j::M).reverse 1 (by decide)")&&s.includes("hL x (List.mem_reverse.mp hx)"));
ck("Fourteen linked row exact",x["SevenLinkedFronts.lean"].includes("(f=14 ∧ c=0 ∧ e=9 ∧ k=0 ∧ d=15)"));
ck("Actual linked-state carry projections used",s.includes("have hrows := hlinked")&&s.includes("SevenLinkedFronts] at hrows"));
ck("Unique-front producer uses same original V B",s.includes("returning_phase10_twelve_one_phase7_thirteen_twelve\n    Q h R z hz hrow10 V B htrace"));
ck("Physical13/12 fixes x6 k0",x["NextFronts.lean"].includes("(p=15 ∧ b=13 ∧ a=7 ∧ u=13 ∧ c=1 ∧ l=1 ∧\n    x=6 ∧ k=0 ∧ e=0 ∧ v=12 ∧ d=1)")&&s.includes("hfixed : x=6 ∧ k=0"));
ck("All raw actual-word arguments supplied",s.includes("F E D hD hf14 hboundary.1 hboundary.2 hEfull1 hfull6"));
ck("Nine-row current c1 branches exact",p.includes("(d=15 ∧ c=1 ∧ a=12 ∧ t=11 ∧ n=0 ∧ w=3 ∧ q=7)")&&p.includes("(d=15 ∧ c=1 ∧ a=12 ∧ t=11 ∧ n=1 ∧ w=4 ∧ q=8)"));
ck("Original third-state q7/q8 B rows exact",f["support/accepted_third_state.lean.txt"].includes("(x=7 ∧ c=1 ∧ r=15 ∧ q=1 ∧ b=14)")&&f["support/accepted_third_state.lean.txt"].includes("(x=8 ∧ c=0 ∧ r=16 ∧ q=1 ∧ b=15)"));
ck("Complete actual scalar transport arguments",s.includes("(B.tail.headD 0) hd15 hDr1 hcorrelation hstates"));
ck("No ShiftedNine API reconstruction",!s.includes("ShiftedNine")&&!s.includes("CarryLifts"));
ck("No diagnosed rewrite/simproc misuse",!/\brw\s*\[[^\]]*Nat\.reduce/s.test(s)&&!s.includes("Nat.reduceEq"));
ck("No admitted or alternate-engine proof",!/\b(sorry|admit|native_decide|run_tac)\b|\baxiom\s/.test(s));
ck("Accounting namespace local",s.includes("open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge"));
ck("Exact inherited options",JSON.stringify(s.match(/^set_option.*$/gm))===JSON.stringify(p.match(/^set_option.*$/gm)));
ck("Outside36, own gate pending",r.selection==="OUTSIDE_FROZEN_COMPLETION36"&&r.status==="SOURCE_COMPLETE_PEER_REVIEW_AND_NATIVE_PENDING");
return{schema:"p196-b12-fourteen-late-reverse-static-checks/v1",status:checks.every(x=>x.passed)?"PASS":"FAIL",execution_context:"CLOUD_V8_TEXT_HASH_AND_INTERFACE_ONLY",passed:checks.filter(x=>x.passed).length,total:checks.length,checks,compiler_calls:0,checker_calls:0,accepted_replays:0,numeric_queries:0};
}

function reviewCenteredSameRows(I){
const {H,U}=new Function(I.engine+"return {H,U};")(),checks=[],findings=[];
const tk=s=>(s.match(/[A-Za-z_][A-Za-z0-9_']*|[0-9]+|[^\s]/gu)||[]).join(" "),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const ck=(id,ok,detail={})=>checks.push({id,passed:!!ok,detail});
for(const k of Object.keys(I.raw))ck("pin."+k,eq(H.textPin(I.raw[k]),I.pins[k]),H.textPin(I.raw[k]));
const names=["actual_center_cut_lower","actual_seventh_iterate_matches","actual_profiled_center_guard_pullback"],arities=[5,8,10],ns=[["t","cut","f","hLate","hf"],["t","cut","L","f","s","ht","hf","hs"],["t","cut","L","f","d","s","ht","hf","hRun","hWidth"]];
let j=0;const aud=I.raw.audit.replace(/^example\b/gm,()=>"theorem audit_"+j++);
ck("three_audits",j===3);
for(let k=0;k<3;k++){const s=U.signature(I.raw.source,names[k]),a=U.signature(aud,"audit_"+k);ck("domain."+k,eq(s.names,ns[k])&&s.names.length===arities[k],{names:s.names});ck("complete_type."+k,tk(s.source_type)===tk(I.contracts[k]));ck("full_audit."+k,tk(a.source_type)===tk(I.contracts[k]));ck("audit_apply."+k,tk(U.decl(aud,"audit_"+k)).includes(tk("exact P196.Direct196Nongrowth.CenteredFirstHitSameRows."+names[k]+" "+ns[k].join(" "))));ck("print_axioms."+k,I.raw.source.includes("#print axioms "+names[k]));}
const api=[["prefix","canonical_columns_agree",["n","d","e","L","W","hd","he"],"L = W ∧ ∀ i, i < L → columnSum d L i = columnSum e W i"],["foundation","numeric196_width_bounds",["K"],"∃ e W, Canonical (Lychrel196.orbit 196 K) e W ∧ K+11 ≤ 4*W ∧ 2*W ≤ K+7"],["foundation","iterPairs_representation",["n","d","q","L","k","hcan","hrep"],"∃ e, Canonical (orbit n k) e (iterPairs q L k).1 ∧ (∀ i, i < (iterPairs q L k).1 → columnSum e (iterPairs q L k).1 i = (iterPairs q L k).2 i)"],["foundation","carry_congr_upto",["q","r","L","h"],"∀ i, i ≤ L → carry q i = carry r i"],["foundation","orbit_add",["n","a","b"],"orbit n (a + b) = orbit (orbit n a) b"]];
for(const[key,n,args,type]of api){const p=U.signature(I.raw[key],n);ck("api_names."+n,eq(p.names,args));ck("api_return."+n,tk(p.returnType)===tk(type));}
ck("run_fields",tk(I.raw.full).includes(tk("profiled : ProfiledRun t L k d e terminal_guard : TerminalGuard k L e")));
ck("canonical_start",I.raw.global.includes("start : Canonical (orbit 196 (t - k + 1)) e L"));
const guard="| 3 => ∀ i, i < L → DoubleLowGuard (columnSum e L i) (carry (columnSum e L) i + carry (columnSum e L) (L - 1 - i)) (carry (nextColumns (columnSum e L) L) i + carry (nextColumns (columnSum e L) L) (L - 1 - i))";
ck("exact_guard3",tk(I.raw.full).includes(tk(guard)));
const joins=[
"DecimalWidthGrowth.numeric196_width_bounds (t-3)",
"DecimalPrefixObstruction.canonical_columns_agree (orbit 196 (t-3)) f z (2*cut+1) W hf hz",
"iterPairs_representation (orbit 196 (t-3)) f (columnSum f (2*cut+1)) (2*cut+1) 7 hf (fun _ _ => rfl)",
"have hTime : t-3+7=t+4 := by omega",
"rw [← LychrelCertificates.orbit_add, hTime] at h",
"DecimalPrefixObstruction.canonical_columns_agree (orbit 196 (t+4)) y s z.1 L hyAt hs",
"exact (hCols i (by omega)).symm.trans (hRep i (by omega))",
"carry_congr_upto (columnSum s L) z.2 L hFinite",
"have hStartTime : t+6-3+1=t+4 := by omega",
"have h := hRun.profiled.run.start",
"actual_seventh_iterate_matches t cut L f s ht hf hs",
"have hL : L=2*cut+5 := hSame.1.symm.trans hWidth",
"have hIndex : cut+2<L := by omega",
"have hReflection : L-1-(cut+2)=cut+2 := by omega",
"hRun.terminal_guard (cut+2) hIndex",
"rw [hReflection] at hGuard",
"rw [hSame.2.1 (cut+2) hIndex, hSame.2.2 (cut+2) (Nat.le_of_lt hIndex)] at hGuard",
"exact ⟨hL, hSame.2.1, hSame.2.2, hGuard⟩"];
for(let k=0;k<joins.length;k++)ck("proof_join."+k,tk(I.raw.source).includes(tk(joins[k])),{fragment:joins[k]});
ck("integer_width_bound",110-6===104&&104-3+11===112&&4*(2*13+1)===108&&112>108,{facts:["110<=t+6","(t-3)+11<=4*(2*cut+1)"],impossible_if_cut_at_most13:"112<=108",conclusion:"14<=cut"});
ck("seven_step_clock",-3+7===4,{guard:"3<=t"});ck("first_hit_start_clock",6-3+1===4);ck("center_reflection",5-1-2===2,{identity:"(2*cut+5)-1-(cut+2)=cut+2"});
ck("exact_imports",eq([...I.raw.source.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction","P196.Direct196Nongrowth.FullProfiledFrontier"]));
ck("only_three_endpoints",eq([...I.raw.source.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),names));
for(const key of["source","audit"]){const clean=I.raw[key].replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");ck("ordinary_Lean."+key,!/\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b/.test(clean));ck("explicit_binders."+key,clean.includes("set_option autoImplicit false"));ck("no_private_helpers."+key,!/^private (theorem|def)/m.test(clean));}
findings.push("Full3 has exact arities5/8/10 and complete literal audits.","The SAME canonical F width yields cut>=14 from global110 without an added width premise.","Seven literal folded steps from F@(t-3) give the SAME actual S@(t+4).","Canonical uniqueness identifies complete finite columns; carry_congr_upto transfers all actual carries.","FullProfiledRun at t+6,k3 supplies its start at t+4, with no new witness selection.","The exact center reflection follows only after the literal output width2cut+5 is supplied.","The nextColumns carry sum remains on SAME actual S; no replacement or bound is fabricated.","No centered profile, F5 arm, occurrence or False result is assumed or proved.","This is source/API review, not Lean compilation.");
return{schema:"p196-independent-centered-first-hit-same-rows-v1",status:"SOURCE_REVIEW_ONLY_UNCOMPILED",passed:checks.every(x=>x.passed),checks,findings,scope:{full_endpoints:3,arities,native:false,source_changed:false,audit_changed:false,old_producer_replayed:false}};
}

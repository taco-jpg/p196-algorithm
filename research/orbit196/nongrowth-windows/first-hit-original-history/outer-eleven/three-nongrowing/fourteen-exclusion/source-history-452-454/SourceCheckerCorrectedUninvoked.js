function checkK3FourteenSource433(I,U){
const checks=[], req=(id,pass,detail=null)=>checks.push({id,pass:!!pass,detail}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),raw=s=>U.rawIdentity(U.utf8Encode(s,33554432)),e=r=>I.pool[I.roles[r]],b=r=>e(r).body,j=r=>JSON.parse(b(r));
function header(s,n){const a=s.indexOf("theorem "+n),z=s.indexOf(" := by",a);if(a<0||z<a)throw Error("header "+n);return s.slice(a,z);}
function binders(s,nat=false){let out=[],d=0,a=-1;for(let k=0;k<s.length;k++){const c=s[k];if(c==="("){if(!d)a=k+1;d++;}else if(c===")"){d--;if(!d){const p=s.slice(a,k),q=p.indexOf(":");if(q>=0&&(!nat||p.slice(q+1).trim()==="Nat"))out.push(...p.slice(0,q).trim().split(/\s+/));}}else if(c===":"&&!d)break;}return out;}
function decl(s,n){const m=new RegExp("(^|\\n)(?:private )?(?:theorem|def|lemma) "+n+"\\b","m").exec(s);if(!m)throw Error("decl "+n);const t=s.slice(m.index+(m[1]?1:0)),z=/\n(?:private )?(?:theorem|def|lemma) |\n#print |\nend /.exec(t);return(z?t.slice(0,z.index):t).trimEnd()+"\n";}
function clean(s){let out="",d=0,l=false;for(let k=0;k<s.length;k++){const p=s.slice(k,k+2);if(l){if(s[k]==="\n"){l=false;out+="\n";}continue;}if(d){if(p==="/-"){d++;k++;}else if(p==="-/"){d--;k++;}else if(s[k]==="\n")out+="\n";continue;}if(p==="--"){l=true;k++;continue;}if(p==="/-"){d=1;k++;continue;}out+=s[k];}if(d)throw Error("comment");return out;}
req("schema",I.schema==="p196-root179-k3-fourteen-complete-source-input-v1");req("source-only",I.status==="SOURCE_ONLY_UNCOMPILED");req("body-count",Object.keys(I.pool).length===33&&I.inventory.whole_bodies===33);
let total=0;for(const[g,x]of Object.entries(I.pool)){const r=raw(x.body);total+=r.bytes;req("git:"+g,r.computed_git_blob===g);req("identity:"+g,same(r,x.record));req("roles:"+g,x.roles.every(k=>I.roles[k]===g));}req("member-bytes",total===1174623&&total===I.inventory.member_bytes);
for(const[r,g]of Object.entries(I.roles))req("role-held:"+r,!!I.pool[g]&&I.pool[g].roles.includes(r));
const s=b("selected_source"),a=b("selected_audit"),cs=clean(s),ca=clean(a),map=j("operand_map"),ledger=j("manual_ledger"),history=j("source_history"),first=j("first_complete"),pm=j("premise_map_first");

req("source-pin",I.roles.selected_source==="2ff13a4a5c505ac0641c97fd5830b340924cb102");req("audit-pin",I.roles.selected_audit==="5d8f88499a5c5ef935ac1e2934b5f4b50398f128");req("source-bytes",e("selected_source").record.bytes===9411);req("audit-bytes",e("selected_audit").record.bytes===1744);
req("one-direct-import",(s.match(/^import /gm)||[]).length===1&&s.startsWith("import P196.Direct196Nongrowth.K3NotNineEarlierHistoryResidual\n"));req("audit-direct-import",a.startsWith("import P196.Direct196Nongrowth.K3NotNineThreeNongrowingFourteenExclusion\n"));
req("no-placeholder",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(cs+" "+ca));req("one-public",(cs.match(/^theorem /gm)||[]).length===1);req("eleven-private",(cs.match(/^private theorem /gm)||[]).length===11);
const ep="global_not_nine_three_nongrowing_without_fourteen",h=header(s,ep),old=header(b("global_parent"),"global_not_nine_earlier_history"),names=["t","ell","W","d","e","g","hCommon","hK3"],last="    (hK3 : K3NotNine t ell W d e g)";
req("original-eight",same(binders(h),names)&&same(binders(old),names));req("literal-eight",h.slice(h.indexOf("\n")+1,h.indexOf(last)+last.length)===old.slice(old.indexOf("\n")+1,old.indexOf(last)+last.length));
req("whole-parent-type",h.includes("(ExistingHeadRefinement t ell W d e g ∧\n      ∃ (p : Nat → Nat) (L : Nat), EarlierHistory t W g p L) ∧"));req("whole-parent-call",s.includes("have hOld := global_not_nine_earlier_history t ell W d e g hCommon hK3\n  refine ⟨hOld,?_⟩"));
req("seven-consequent-inlets",s.includes("intro p L hHistory hEleven hcU hcT hcR"));req("remove-only-fourteen",h.includes("columnSum g W 1∈[0,2,3,9,11]")&&!h.includes("columnSum g W 1=2"));req("no-caller-prefix",!h.includes("hPrefix")&&!h.includes("DoubleLowGuard"));
req("source-query",s.includes("#print axioms "+ep));req("audit-query",a.includes("#print axioms "+ep));
req("full-eight-audit",a.includes("example "+h.slice(h.indexOf("(t ell W : Nat)"))+" :=\n  "+ep+"\n    t ell W d e g hCommon hK3"));req("two-audits",(a.match(/^example /gm)||[]).length===2);
const p=a.indexOf("\nexample ",a.indexOf("example ")+1),q=a.indexOf(" :=",p);req("full-fifteen-binders",same(binders(a.slice(p+1,q)),names.concat(["p","L","hHistory","hEleven","hcU","hcT","hcR"])));
req("full-consequent-call",a.includes("("+ep+"\n    t ell W d e g hCommon hK3).2 p L hHistory hEleven hcU hcT hcR"));req("mapped-arity",map.public_arguments===8&&same(map.original_named_arguments,names)&&same(map.audit_examples.map(x=>x.binders),[8,15]));
req("seven-scalars",ledger.scalar_helpers.length===7&&ledger.counts.max_scalar_nat_values===4);for(const x of ledger.scalar_helpers){req("scalar-count:"+x.name,binders(decl(s,x.name),true).length===x.nat_values);req("manual:"+x.name,x.assessment.length>30);}req("manual-topics",ledger.topics.length===16);
req("growing-literal",decl(s,"growing_balance")===decl(b("forward_frame"),"growing_balance"));for(const x of map.dependency_headers)req("literal-header:"+x.name,b(x.role).includes(x.literal_header));

const fragments=[
["same-history","rcases hHistory with ⟨hp,hL,hWidth,hMap,_hFive,_hFour,_hOuter,hFuture⟩"],
["fourteen-projection","hResidual.2.2 hFourteen"],
["zero-width","simp only [iterPairs, nextWidth, hcU, hCT, hCR, if_true]"],
["active-q-map","∀ i, i<L → Q u L i=columnSum g W i"],
["upper-call","fourteen_fourth_small u L hu (by omega) hcU hcT hcR\n        hQEleven hU1 hU2 hUHigh hTHigh"],
["actual-predecessor","DecimalWidthGrowth.numeric196_width_bounds (t-7)"],
["global-clock","have ht : 110≤t := hCommon.1"],
["step-clock","rw [show t-7+1=t-6 by omega]"],
["representation","representation_next\n      (orbit 196 (t-7)) a A N ha (fun _ _ => rfl)"],
["same-number","DecimalPrefixObstruction.canonical_columns_agree\n      (step (orbit 196 (t-7))) b p (nextWidth A N) L hb hpStep"],
["orientation","(hRep i (by omega)).symm.trans (hSame i (by omega))"],
["nongrowth-contradiction","DecimalPrefixObstruction.no_overflow_outer_ge_two a N ha hZero"],
["outer-equation","next_column_overflow_outer a N ha.1 hGrow"],
["current-carry","q i + q (i - 1) + carry q i + backCarry q L i"],
["third-index","growing_balance a N 3 ha (by decide) (by omega) hGrow"],
["fourth-window","have hLowThree := (low_window a 3).1\n    rw [hLow3] at hLowThree"],
["same-fourth","rw [hActualMap 3 (by omega)] at hLowerFourth"],
["removal","scalar_remove_fourteen (columnSum g W 1) hResidual.1 hNoFourteen"]];
for(const[id,t]of fragments)req(id,s.includes(t));
req("Remaining",b("outer_residual").includes("def Remaining (z : Nat) : Prop := z ∈ [0,2,3,9,11,14]"));
req("FirstComplete",first.source.computed_git_blob===I.roles.selected_source&&first.audit.computed_git_blob===I.roles.selected_audit);
req("historical-pending",s.includes("The predecessor lower bound is under current duplicate/ownership review.")&&map.historical_pending_annotations_preserved.length===2);
req("late-dedup",map.late_ownership.dedup===13892&&history.late_dedup_event===13892);req("no-source-edit",history.source_changes_after_first_publication.length===0);
req("zero-replay",["lean","native","finite_search","old_source_gate","provider_original","ref_mutation"].every(k=>history.actions[k]===0));
req("thirteen-premises",pm.premise_classification.length===13);req("seven-and-ten",pm.exact_global_binding.coarse.length===7&&pm.exact_global_binding.fine.length===10);
req("global-map-source",pm.exact_global_binding.seven_case_source===I.roles.seven_cases&&pm.exact_global_binding.specification_source===I.roles.selected_return);
req("prefix-open",pm.premise_classification.find(x=>x.premise==="hPrefix").classification==="GENUINELY_OPEN_GLOBAL_SELECTION");
req("zero-open",["hF9","hF10","hF11"].every(k=>pm.premise_classification.find(x=>x.premise===k).classification==="GENUINELY_OPEN_ZERO_SELECTION"));
req("seed-direction",pm.exact_global_binding.conditional_return_does_not_supply_FutureGuardEntry===true);req("unheld-import",I.external_status.missing_cached_source.body_held===false);

const inv=j("construction");req("inverse-counts",same(inv.counts,{pairs:2,stages:2,positions:2,complete_bodies:3}));
for(const[g,x]of Object.entries(inv.pool))req("inverse-body:"+g,same(raw(x.body),x.record)&&g===x.record.computed_git_blob);
let stages=0,spans=0;for(const p of inv.pairs){req("new-file:"+p.id,!p.before_exists&&p.after_exists&&p.inverse.restore_absence);let cur=inv.pool[p.before].body;
for(const st of p.stages){stages++;req("before:"+p.id,same(raw(cur),inv.pool[st.before].record));for(const z of st.spans){spans++;req("remove:"+p.id,cur.slice(z.position,z.position+z.remove.length)===z.remove);cur=cur.slice(0,z.position)+z.insert+cur.slice(z.position+z.remove.length);}req("after:"+p.id,cur===inv.pool[st.after].body);}
req("selected-after:"+p.id,cur===b(p.id==="source"?"selected_source":"selected_audit"));
for(const st of [...p.stages].reverse()){for(const z of [...st.spans].reverse()){req("reverse-insert:"+p.id,cur.slice(z.position,z.position+z.insert.length)===z.insert);cur=cur.slice(0,z.position)+z.remove+cur.slice(z.position+z.insert.length);}req("reverse-before:"+p.id,cur===inv.pool[st.before].body);}
req("restore-absence:"+p.id,cur===""&&p.inverse.restore_complete_before_body);}
req("inverse-totals",stages===2&&spans===2);const failed=checks.filter(x=>!x.pass);return{schema:"p196-root179-k3-fourteen-source-checks-v1",status:failed.length?"FAIL_SOURCE_COMPARISON":"PASS_SOURCE_COMPARISON_ONLY",source:e("selected_source").record,audit:e("selected_audit").record,checks,failed,manual_topics:ledger.topics.length,qualification:"Text/interface/identity/inverse observations plus separately recorded manual source mathematics; Lean/native not invoked.",check_count:checks.length};
}

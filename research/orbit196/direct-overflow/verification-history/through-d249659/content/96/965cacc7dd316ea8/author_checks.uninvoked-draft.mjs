export function verifyEarly1213Author(I){
 const checks=[],need=(ok,label,details=null)=>{checks.push({label,passed:!!ok,details});if(!ok)throw Error(label);};
 const clean=s=>s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,""),space=s=>s.replace(/\s+/g," ").trim();
 const source=I.source,old=I.originalSource,audit=I.audit,P=I.plan,L=I.latePlan,D=I.data;
 const insertion="private def widthWithin : Nat → Nat → Nat\n  | 0, _ => 0\n  | fuel+1, n =>\n      if n = 0 then 0 else widthWithin fuel (n/10) + 1\n\n";
 const marker="private def earlyGood (n : Nat) : Bool :=\n";
 need(old.split(marker).length===2,"unique insertion site");
 need((old.match(/DecimalQuantitativeMass\.decimalLength n/g)||[]).length===2,"two original width-expression sites");
 const selected=old.replace(marker,insertion+marker).replaceAll("DecimalQuantitativeMass.decimalLength n","widthWithin 48 n").replace("The new finite claim checks exactly t=0,...,99 on the numeric orbit.","The new finite claim checks exactly t=0,...,99 on the numeric orbit.\nIts structural48-digit width budget is checked through exact value and positive\nleading digit in every row; it is not a premise or an unchecked width bound.");
 need(selected===source,"whole exact forward source selection");
 const inverse=source.replace(insertion,"").replaceAll("widthWithin 48 n","DecimalQuantitativeMass.decimalLength n").replace("The new finite claim checks exactly t=0,...,99 on the numeric orbit.\nIts structural48-digit width budget is checked through exact value and positive\nleading digit in every row; it is not a premise or an unchecked width bound.","The new finite claim checks exactly t=0,...,99 on the numeric orbit.");
 need(inverse===old,"whole exact inverse to preserved draft");
 const s=clean(source),a=clean(audit);
 need(s.startsWith("import P196.Direct196Overflow.BFwdW3LateTwelveThirteenReuse\n")&&(s.match(/^import /gm)||[]).length===1,"sole frozen late parent import");
 need(!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(s),"no proof hole/custom axiom/native_decide");
 need((s.match(/^theorem /gm)||[]).length===1,"one public theorem");
 need((s.match(/^private theorem /gm)||[]).length===2,"two private proof steps");
 need((s.match(/^private def /gm)||[]).length===3,"three private computational definitions");
 need((s.match(/decide \+kernel/g)||[]).length===1,"one closed finite kernel calculation");
 need(s.includes("∀ t : Fin 100, earlyGood (orbit 196 t.val) = true"),"exact Fin100 finite claim");
 need(s.includes("value e W = n")&&s.includes("0 < e (W-1)")&&s.includes("3 ≤ W"),"computed width is validated, not assumed");
 need(s.includes("wordPrefix (columnSum e W) 3 ≠ [12,13,3]")&&s.includes("wordPrefix (columnSum e W) 3 ≠ [12,13,12]"),"both exact early forbidden triples");
 need(s.includes("of_decide_eq_true (early_prefixes_checked ⟨t,ht⟩)"),"finite predicate proof extraction");
 need(s.includes("obtain ⟨width,digits⟩ := canonical_unique hcan hnumeric"),"accepted canonical uniqueness on same supplied row");
 need(s.includes("have room : 3 ≤ L := by omega")&&s.includes("have reflected : L-1-i < L := by omega"),"width and reflected digit domain explicit");
 need(s.includes("rw [← width,digits i hi,digits (L-1-i) reflected]"),"both physical digit equalities applied in domain");
 need(s.includes("apply List.map_congr_left")&&s.includes("List.mem_range.mp hi"),"whole three-column prefix transfer");
 need(s.includes("checked.2.2.2.1 (samePrefix.symm.trans h)")&&s.includes("checked.2.2.2.2 (samePrefix.symm.trans h)"),"both early inequalities transfer to supplied d/L");
 need(s.includes("by_cases ht : 100 ≤ t")&&s.includes("actual_early_twelve_thirteen_absent t L d hcan (by omega)"),"exhaustive early/late time split");
 need(s.includes("BFwdW3LateTwelveThirteenReuse.actual_late_twelve_thirteen_three_family_impossible\n        t L j d hj hcan ht hhead"),"exact frozen late API application");
 need(!/\biterPairs_representation\b|\bmkPrivateNameCore\b/.test(s),"no copied iterator bridge or private-name dependency");
 const head=/^theorem actual_twelve_thirteen_three_family_impossible(.*?) := by/ms.exec(s),oldHead=/^theorem actual_twelve_thirteen_three_family_impossible(.*?) := by/ms.exec(clean(old));
 need(!!head&&!!oldHead&&head[1]===oldHead[1],"public type literal across evaluation selection");
 need(space(head[1])==="(t L j : Nat) (d : Nat → Nat) (hj : j < 2) (hcan : Canonical (orbit 196 t) d L) (hhead : wordPrefix (columnSum d L) 3 = [12,13,3+9*j]) : False","complete all-time public type has only bit/canonical/head premises");
 const ep="Direct196Overflow.BFwdW3TwelveThirteenReuse.actual_twelve_thirteen_three_family_impossible";
 need(space(a).includes("#check ("+ep+" : ∀ (t L j : Nat) (d : Nat → Nat), j < 2 → Canonical (orbit 196 t) d L → wordPrefix (columnSum d L) 3 = [12,13,3+9*j] → False)"),"complete quantified full1 audit");
 need((a.match(/^#check /gm)||[]).length===1&&(a.match(/^#print axioms /gm)||[]).length===1,"full1 audit/one print");
 need(s.includes("#print axioms actual_twelve_thirteen_three_family_impossible\n")&&a.includes("#print axioms "+ep+"\n"),"exact source and audit endpoint");
 need(I.bridge.includes("L = W ∧ ∀ i, i < L → d i = e i"),"accepted canonical_unique digit domain");
 need(I.foundation.includes("def Canonical (n : Nat) (d : Nat → Nat) (L : Nat) : Prop :=\n  0 < L ∧ (∀ i, i < L → d i ≤ 9) ∧ 0 < d (L - 1) ∧ value d L = n"),"exact inherited Canonical fields");
 need(I.foundation.includes("def columnSum (d : Nat → Nat) (L : Nat) (i : Nat) : Nat :=\n  d i + reflected d L i"),"exact inherited columnSum representation");
 need(D.rows.length===101&&D.check_count===405&&D.failure_count===0&&D.checks.every(x=>x.passed),"original numerical observation retained");
 let n=196n;
 for(let t=0;t<100;t++){
  const row=D.rows[t];let x=n,W=0;for(let fuel=48;fuel>0&&x!==0n;fuel--){x/=10n;W++;}
  const e=i=>Number((n/(10n**BigInt(i)))%10n);
  let value=0n,power=1n;for(let i=0;i<W;i++){value+=BigInt(e(i))*power;power*=10n;}
  const prefix=[0,1,2].map(i=>e(i)+e(Math.max(0,W-1-i)));
  const excluded=prefix[0]===12&&prefix[1]===13&&(prefix[2]===3||prefix[2]===12);
  need(row.t===t&&row.value===n.toString()&&W===row.width&&JSON.stringify(prefix)===JSON.stringify(row.prefix)&&W>=3&&e(W-1)>0&&value===n&&!excluded,"selected finite predicate exactly true t="+t,{width:W,prefix});
  n+=BigInt(n.toString().split("").reverse().join(""));
 }
 need(n.toString()===D.rows[100].value&&D.rows[100].value==="44757771534490515617290699271508443627774644".replace("715084","715615084"),"exact accepted N100 anchor");
 need(P.provider_count===27&&P.accepted_provider_count===26&&P.pending_provider_count===1&&P.node_count===28,"minimal27/28 pending-parent plan");
 need(P.standard_runtime_roots.join(",")==="Std","Std-only external roots");
 const order=new Map(P.topological_order.map((m,i)=>[m,i]));let edges=0;
 for(const[m,r]of Object.entries(L.providers)){
  need(JSON.stringify(r)===JSON.stringify(P.providers[m]),"literal inherited provider "+m);
 }
 for(const[m,deps]of Object.entries(P.graph))for(const d of deps){if(d==="Std")continue;edges++;need(order.has(d)&&order.get(d)<order.get(m),"topological edge "+m+" -> "+d);}
 need(edges===43&&P.project_import_edges===43,"exact43 project import edges");
 const parent=P.providers[L.target.module];
 need(parent.object===null&&parent.verification_status==="SOURCE_ONLY_PENDING_NATIVE_AT_AUTHOR_FREEZE"&&parent.authority.native_acceptance_imputed===false,"late parent pending preserved");
 need(JSON.stringify(parent.source)===JSON.stringify(L.target.source)&&JSON.stringify(parent.audit)===JSON.stringify(L.target.audit),"literal frozen late source/audit pins");
 need(P.target.full_theorem_assertions===1&&P.target.definition_signatures===0&&P.target.definition_body_assertions===0,"full1/no public predicates");
 need(P.native_actions===0&&P.accepted_dependency_replays===0&&P.accepted_dependency_rebuilds===0,"no native or accepted supplier action");
 return{schema:"p196.early1213-author-validation.v1",status:"PASS_AUTHOR_STATIC_AND_NUMERICAL_CHECKS_ONLY",checks,check_count:checks.length,failure_count:checks.filter(x=>!x.passed).length,source_authorship:"/root/lean_environment/retained169_scope_check",independent_peer:false,native_actions:0,kernel_actions:0};
}

return function(T,pins,H){
const out=[];const ck=(n,v)=>out.push({name:n,pass:!!v}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ws=s=>s.replace(/\s+/g," ").trim(),clean=s=>s.replace(/\/-[\s\S]*?-\//g,"").trim();
function D(s,n){const m=new RegExp("^(?:private )?(?:theorem|def|abbrev) "+n+"\\b","m").exec(s);if(!m)throw Error(n);const t=s.slice(m.index),e=/\n(?:private )?(?:theorem|def|abbrev|instance|macro|end|#print)\b/.exec(t.slice(1));return clean(e?t.slice(0,e.index+1):t);}
for(const k in pins)ck("pin "+k,eq(H.pin(T[k]),pins[k]));const s=T.source,p=JSON.parse(T.plan),x=p.targets[0],cs=JSON.parse(T.contracts),M="P196.OriginalForwardInvariant.FoldedPrefix4194";
ck("selected module",x.module===M&&cs.module===M);for(const[k,v]of[["source","source"],["full","audit"],["imported","imported_audit"],["contracts","contracts"]])ck("exact target "+k,eq(x[v],pins[k]));
ck("no proof escape",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(clean(s)));ck("explicit parser settings",s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false"));ck("no actual orbit assumption",!/\b(orbit|Canonical|orbit196)\b/.test(clean(s)));
for(const c of cs.theorems){const d=D(s,c.name);ck("literal public header "+c.name,ws(d.slice(0,d.indexOf(":=")))===ws(c.header));ck("complete full type "+c.name,ws(T.full).includes(ws("example : "+c.full_type+" := @"+M+"."+c.name)));}
const guard=D(s,"PrefixGuard"),body=guard.slice(guard.indexOf(":=")+2).trim();ck("complete predicate body",ws(body)===ws(cs.definitions[0].body));ck("full predicate equality",ws(T.full).includes(ws("example (w : Word) : PrefixGuard w = ("+body+") := rfl")));
const q=z=>[...z.matchAll(/^#print axioms (\S+)/gm)].map(v=>v[1].split(".").pop());ck("eight matching axiom queries",q(s).length===8&&eq(q(s),q(T.full))&&eq(q(s),q(T.imported))&&eq(q(s),cs.query_names.map(x=>x.split(".").pop())));ck("exact8/0/8/8",eq(x.queries,[8,0,8,8])&&eq(cs.queries,[8,0,8,8]));ck("7theorems1predicate",cs.theorems.length===7&&cs.definitions.length===1);
ck("full reconstructed prefix",body.includes("wordPrefix (columns w) 3")&&!body.includes("pairs.take"));ck("ready width and two exact entries",body.includes("Ready w")&&body.includes("3 ≤ width w")&&body.includes("⟨[7], some 18⟩")&&body.includes("⟨[15], some 16⟩"));
const full=D(s,"full_prefix_fold"),step=D(s,"folded_prefix_mem_step"),closed=D(s,"prefix_guard_original_closed"),rec=D(s,"recognized_prefix_guard_closed");
const needles=[
["prefix reconstruction guard",full,"(ha : Admissible L q) (k : Nat) (room : k ≤ L)"],
["exact original reconstructed columns",full,"reuseFoldedNumeric[columns_foldPrefix] ha i (Nat.lt_of_lt_of_le (List.mem_range.mp hi) room)"],
["same actual q L",step,"let q := columns w let L := width w"],
["original ready to admissible",step,"have ad : Admissible L q := ready_admissible ready"],
["original next admissibility",step,"NormalizationBridge.admissible_next q L ad"],
["width monotonic API",step,"Agent124.Forward.iterPairs_width_ge q L 1"],
["exact folded width",step,"reuseFoldedNumeric[width_foldPrefix] nextAd"],
["exact folded prefix",step,"full_prefix_fold nextAd 3 nextRoom"],
["bounded coefficients",step,"have bounded : ∀ x ∈ wordPrefix q 3, x < 19"],
["prefix exact length",step,"have length : (wordPrefix q 3).length = 3"],
["same actual inner carry",step,"have innerBit : DecimalDigits.carry q (L - 3) ≤ 1"],
["original forward exact rewrite",step,"rw [← actual_forwardPrefix q L 3 ad room]"],
["original closed supplier",step,"Agent124.Forward.mem_forward (by decide) Agent124.FwdW3.closed bounded length member innerBit"],
["seed exact accepted step",D(s,"prefix_guard_step"),"rw [seedCase, reuseFoldedNumeric[seed_stepWord]]"],
["first exact new step",D(s,"first_image"),"stepWord (⟨[15], some 16⟩ : Word) = (⟨[6,13], none⟩ : Word)"],
["main guard step",D(s,"prefix_guard_step"),"folded_prefix_mem_step w ready mainCase.1 mainCase.2"],
["original arbitrary admissible interface",closed,"(ad : Admissible L q) (selected : PrefixGuard (foldPrefix L q))"],
["original folded-step equality",closed,"rwa [stepWord_foldPrefix ad] at next"],
["recognizer equivalence retained",rec,"(recognizes : ∀ w : Word, M.accepts w ↔ PrefixGuard w)"],
["original Closed target",rec,"Closed M"],
["original Closed application",rec,"prefix_guard_original_closed L q ad ((recognizes _).mp accepted)"]];
for(const[n,h,v]of needles)ck(n,ws(h).includes(ws(v)));
ck("one existing tree lookup",(s.match(/decide \+kernel/g)||[]).length===1&&D(s,"second_image_prefix_mem").includes("Mem Agent124.FwdW3.fset [6,13,13]"));
ck("private Numeric supplier exact",s.includes("let supplier := "+String.fromCharCode(96)+"P196.OriginalArithmeticGuard.Numeric")&&s.includes("let space := "+String.fromCharCode(96)+"P196.OriginalArithmeticGuard"));
ck("Numeric width statement exact",ws(D(T.numeric,"width_foldPrefix")).includes(ws("(ha : Admissible L q) : width (foldPrefix L q) = L")));
ck("Numeric columns statement exact",ws(D(T.numeric,"columns_foldPrefix")).includes(ws("∀ i, i < L → columns (foldPrefix L q) i = q i")));
ck("original forward boundary exact",ws(D(T.actualPrefix,"actual_forwardPrefix")).includes(ws("forwardPrefix (wordPrefix q k) (DecimalDigits.carry q (L - k)) = wordPrefix (nextColumns q L) k")));
ck("original mem_forward closure/carry contract",D(T.forward,"mem_forward").includes("(hk : k ≤ 32)")&&D(T.forward,"mem_forward").includes("(he : e ≤ 1)")&&D(T.forward,"mem_forward").includes("Mem t (forwardPrefix w e)"));
ck("original set closed at k3",T.final.includes("theorem closed : fset.All (fun c _ => fwdOK fset 3 c = true)"));
ck("original Closed all Lq",ws(D(T.core,"Closed")).endsWith(ws("∀ L q, Admissible L q → M.accepts (foldPrefix L q) → M.accepts (foldPrefix (nextWidth q L) (nextColumns q L))")));
const rep=JSON.parse(T.repair);let old=s;for(const e of rep.edits.slice().reverse()){ck("repair unique selected replacement "+e.new.slice(0,30),old.split(e.new).length===2);old=old.replace(e.new,e.old);}ck("complete inverse original source",eq(H.pin(old),rep.original));ck("repair exact selected",eq(H.pin(s),rep.selected));ck("public headers retained across repair",cs.theorems.every(c=>ws(D(old,c.name).split(":=")[0])===ws(c.header)));
const g=p.graph,rows={...p.providers,[M]:x},mods=Object.keys(g),order=p.topological_order,pos=new Map(order.map((m,i)=>[m,i]));
ck("32 originals zero pending target",Object.keys(p.providers).length===32&&Object.keys(p.pending_providers).length===0&&p.targets.length===1);ck("33 exact nodes",mods.length===33&&eq(mods.slice().sort(),Object.keys(rows).sort()));ck("project-only graph matches imports",mods.every(m=>eq(g[m],rows[m].imports.filter(x=>x.startsWith("P196.")))));let edges=0,bad=0;for(const m of mods)for(const d of g[m]){edges++;if(!(d in g)||!(pos.get(d)<pos.get(m)))bad++;}ck("50 closed acyclic edges",edges===50&&bad===0);ck("order33 once",order.length===33&&new Set(order).size===33);const seen=new Set();function visit(m){if(seen.has(m))return;seen.add(m);for(const d of g[m]||[])visit(d);}visit(M);ck("all33 reachable",seen.size===33);ck("selected owner Core original",p.selected_owner_core_source.git_blob===pins.core.git_blob&&p.selected_owner_core_source.git_blob==="e2f8778a589af0f6ff302d2490cbb5a00c8d3ade");ck("selected owner DFA original",p.selected_owner_dfa_source.git_blob==="7754304e87fa3d9c6741827abca2c1e10de7c838");ck("Numeric source exact original",p.providers["P196.OriginalArithmeticGuard.Numeric"].source.git_blob===pins.numeric.git_blob);ck("recognizer remains unsupplied",p.recognizer_witness_supplied===false&&cs.recognizer_witness_supplied===false);ck("target remains pending",x.object===null&&x.status==="SOURCE_ONLY_UNCOMPILED"&&x.source_invocations===0);ck("no replay or ref actions",p.native_actions===0&&p.provider_replays===0&&p.object_acquisitions===0&&p.ref_actions===0);
return{schema:"p196-folded-prefix4194-distinct-source-review-result-v1",status:"SOURCE_ONLY_UNCOMPILED",passed:out.filter(x=>x.pass).length,failed:out.filter(x=>!x.pass).length,checks:out};
};

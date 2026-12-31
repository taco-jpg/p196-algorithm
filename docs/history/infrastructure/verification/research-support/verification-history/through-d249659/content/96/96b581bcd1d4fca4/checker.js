return function(T,pins,H){
const out=[],ck=(name,pass)=>out.push({name,pass:!!pass});
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ws=s=>s.replace(/\s+/g," ").trim(),clean=s=>s.replace(/\/-[\s\S]*?-\//g,"").trim();
function D(s,n){const m=new RegExp("^(?:private )?(?:theorem|def|abbrev) "+n+"\\b","m").exec(s);if(!m)throw Error(n);const t=s.slice(m.index),e=/\n(?:private )?(?:theorem|def|abbrev|instance|inductive|macro|end|#print)\b/.exec(t.slice(1));return clean(e?t.slice(0,e.index+1):t);}
const has=(s,n)=>ws(s).includes(ws(n));
for(const k in pins)ck("exact pin "+k,eq(H.pin(T[k]),pins[k]));
const s=T.source,p=JSON.parse(T.plan),b=JSON.parse(T.parentPlan),c=JSON.parse(T.contracts),x=p.targets[0],M="P196.OriginalForwardInvariant.ReadyPrefixRecognizer",P="P196.OriginalForwardInvariant.FoldedPrefix4194";
ck("module",x.module===M&&c.module===M);
for(const[k,f]of[["source","source"],["full","audit"],["imported","imported_audit"],["contracts","contracts"]])ck("target "+k,eq(x[f],pins[k]));
ck("source-only",p.status.includes("SOURCE_ONLY")&&x.status==="SOURCE_ONLY_UNCOMPILED"&&x.object===null&&x.source_invocations===0);
ck("no proof escape",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(clean(s)));
ck("no actual-orbit narrowing",!/\b(Canonical|orbit196|orbit)\b/.test(clean(s)));
ck("parser settings",s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false"));
for(const q of c.theorems){const d=D(s,q.name);ck("complete header "+q.name,ws(d.slice(0,d.indexOf(":=")))===ws(q.header));ck("full audit "+q.name,has(T.full,"example : "+q.full_type+" := @"+M+"."+q.name));}
const def=D(s,"readyPrefixDFA"),df=c.definitions[0];
ck("concrete definition header",ws(def.slice(0,def.indexOf(":=")))===ws(df.header));
ck("concrete definition body",ws(def.slice(def.indexOf(":=")+2))===ws(df.body));
ck("concrete full audit",has(T.full,"example : DFA 109744 := @"+M+".readyPrefixDFA"));
ck("7 theorem1definition",c.theorems.length===7&&c.definitions.length===1&&x.public_theorem_count===7&&x.concrete_dfa_type_count===1);
const query=t=>[...t.matchAll(/^#print axioms (\S+)/gm)].map(m=>m[1].split(".").pop()),qn=c.query_names.map(n=>n.split(".").pop());
ck("source query order",eq(query(s),qn));ck("full query order",eq(query(T.full),qn));ck("imported query order",eq(query(T.imported),qn));
ck("8/0/8/8 audit counts",eq(c.queries,[8,0,8,8])&&eq(x.queries,[8,0,8,8])&&(T.full.match(/^example\b/gm)||[]).length===8&&!/^#check\b/m.test(s));
ck("finite memory state count",4*(4*19*19*19)===109744&&x.state_count===109744&&c.recognizer_state_count===109744);
ck("four memory forms",has(s,"private inductive Memory where | empty | one (a : Fin 19) | two (a b : Fin 19) | three (a b c : Fin 19)"));
ck("total finite symbol",has(D(s,"symbol"),"⟨q % 19, Nat.mod_lt _ (by decide)⟩"));
ck("exact memory state type",D(s,"memoryEncode").includes("Memory → Fin (4 * (19 * (19 * 19)))"));
ck("encode empty all zeros",has(D(s,"memoryEncode"),"packState (0 : Fin 4) (packState (0 : Fin 19) (packState (0 : Fin 19) (0 : Fin 19)))"));
ck("encode one tag1",has(D(s,"memoryEncode"),"packState (1 : Fin 4) (packState a (packState (0 : Fin 19) (0 : Fin 19)))"));
ck("encode two tag2",has(D(s,"memoryEncode"),"packState (2 : Fin 4) (packState a (packState b (0 : Fin 19)))"));
ck("encode three tag3",has(D(s,"memoryEncode"),"packState (3 : Fin 4) (packState a (packState b c))"));
ck("decode four tags",has(D(s,"memoryDecode"),"if tag.val = 0 then .empty else if tag.val = 1 then .one a else if tag.val = 2 then .two a b else .three a b c"));
ck("decode original projections",["leftState","rightState"].every(n=>D(s,"memoryDecode").includes(n))&&D(s,"memoryDecode").includes("0 < 19 * (19 * 19)"));
ck("decode encode all constructors",has(D(s,"memory_decode_encode"),"cases s <;> simp only [memoryEncode, memoryDecode, leftState_pack, rightState_pack] <;> rfl"));
ck("capture first3 freeze",has(D(s,"memoryStep"),"| .three a b c, _ => .three a b c")&&has(D(s,"capture"),"| a :: b :: c :: _ => .three (symbol a) (symbol b) (symbol c)"));
const mf=D(s,"memoryFinal");
for(const[n,v]of[
["empty rejected","| .empty, _ => False"],
["one even rejected","| .one _, none => False"],
["one odd center reflected","| .one a, some c => Mem Agent124.FwdW3.fset [a.val, c, a.val]"],
["two even reflected","| .two a b, none => Mem Agent124.FwdW3.fset [a.val, b.val, b.val]"],
["two odd center","| .two a b, some c => Mem Agent124.FwdW3.fset [a.val, b.val, c]"],
["three actual first3","| .three a b c, _ => Mem Agent124.FwdW3.fset [a.val, b.val, c.val]"]
])ck(n,has(mf,v));
ck("no new table lookup theorem",!/decide \+kernel/.test(s)&&!/\bFwdW3\.closed\b/.test(s));
ck("memory DFA transition",has(D(s,"memoryDFA"),"step s q := memoryEncode (memoryStep (memoryDecode s) q)"));
ck("memory DFA final",has(D(s,"memoryDFA"),"final s c := decide (memoryFinal (memoryDecode s) c)"));
ck("run generalizes start",has(D(s,"memory_decode_run"),"induction xs generalizing s with")&&has(D(s,"memory_decode_run"),"rw [DFA.run_cons, ih]")&&D(s,"memory_decode_run").includes("rw [memory_decode_encode]"));
ck("three memory constant fold",D(s,"memoryRun_three").includes("induction xs with")&&has(D(s,"memoryRun_three"),"change memoryRun (.three a b c) qs = .three a b c"));
ck("capture arbitrary suffix",has(D(s,"memoryRun_empty"),"exact memoryRun_three _ _ _ xs"));
ck("accepts original boolean semantics",has(D(s,"memory_accepts"),"change decide (memoryFinal (memoryDecode (memoryDFA.run memoryDFA.start w.pairs)) w.center) = true ↔ _"));
ck("empty start exact",has(D(s,"memory_accepts"),"have start : memoryDecode memoryDFA.start = Memory.empty := rfl"));
ck("accepts uses exact run/capture",has(D(s,"memory_accepts"),"rw [decide_eq_true_eq, memory_decode_run]")&&has(D(s,"memory_accepts"),"rw [start, memoryRun_empty]"));
const rp=D(s,"memory_ready_prefix");
ck("Ready assumption explicit",has(rp,"(w : Word) (ready : Ready w)"));
ck("full prefix not pairs.take",has(rp,"3 ≤ width w ∧ Mem Agent124.FwdW3.fset (wordPrefix (columns w) 3)")&&!rp.includes("pairs.take"));
ck("same first coefficient bound",has(rp,"have boundA : a ≤ 18 := ready.2.2.1 ⟨0, ready.1⟩"));
ck("same second coefficient bound",has(rp,"have boundB : b ≤ 18 := ready.2.2.1 ⟨1, oneRoom⟩"));
ck("same third coefficient bound",has(rp,"have boundC : c ≤ 18 := ready.2.2.1 ⟨2, by omega⟩"));
for(const[n,v]of[
["exact width3","3 ≤ 3 ∧ Mem Agent124.FwdW3.fset [a,c,a]"],
["exact width4","3 ≤ 4 ∧ Mem Agent124.FwdW3.fset [a,b,b]"],
["exact width5","3 ≤ 5 ∧ Mem Agent124.FwdW3.fset [a,b,c]"],
["first3 room","have room : 3 ≤ width (⟨a :: b :: c :: xs, center⟩ : Word)"]
])ck(n,has(rp,v));
ck("modulo values recover originals",["Nat.mod_eq_of_lt smallA","Nat.mod_eq_of_lt smallB","Nat.mod_eq_of_lt smallC"].every(n=>rp.includes(n)));
ck("Ready original bounded full coefficients",has(D(T.core,"Ready"),"(∀ i : Fin (width w), columns w i.val ≤ 18)"));
ck("full coefficient representation",has(D(T.core,"fullCoefficients"),"w.pairs ++ w.center.toList ++ w.pairs.reverse"));
ck("columns original getD",has(D(T.core,"columns"),"(fullCoefficients w).getD i 0"));
ck("original DFA start zero",has(T.dfa,"def start {N : Nat} (M : DFA N) : Fin N := ⟨0, M.positive⟩"));
ck("original DFA list run",has(T.dfa,"def run {N : Nat} (M : DFA N) (a : Fin N) (xs : List Nat) : Fin N := xs.foldl M.step a"));
ck("original DFA final center",has(T.dfa,"M.final (M.run M.start w.pairs) w.center = true"));
ck("original product union iff",has(D(T.product,"union_accepts"),"(union A B).accepts w ↔ A.accepts w ∨ B.accepts w"));
ck("original product intersection iff",has(D(T.product,"intersection_accepts"),"(intersection A B).accepts w ↔ A.accepts w ∧ B.accepts w"));
ck("original exception4",has(D(T.recognizer,"exceptionDFA"),": DFA 4 where"));
ck("exact exception words",has(D(T.recognizer,"exceptionWords_iff"),"ExceptionWords w ↔ w = ⟨[7], some 18⟩ ∨ w = ⟨[15], some 16⟩"));
ck("recognition guarded",has(D(s,"readyPrefixDFA_accepts"),"(w : Word) (ready : Ready w)"));
ck("recognition uses original exceptions",has(D(s,"readyPrefixDFA_accepts"),"rw [union_accepts, exception_accepts, exceptionWords_iff, memory_accepts, memory_ready_prefix w ready]"));
ck("guard readiness retained",has(D(s,"readyPrefixDFA_accepts"),"refine ⟨ready, ?_⟩"));
ck("seed accepted by same equivalence",has(D(s,"readyPrefixDFA_seed"),"(readyPrefixDFA_accepts _ prefix_guard_seed.1).mpr prefix_guard_seed"));
ck("first accepted by same equivalence",has(D(s,"readyPrefixDFA_first"),"(readyPrefixDFA_accepts _ prefix_guard_first.1).mpr prefix_guard_first"));
ck("original closure arbitrary L q",has(D(s,"readyPrefixDFA_closed"),"intro L q ad accepted"));
ck("original admissible fold Ready",has(D(s,"readyPrefixDFA_closed"),"(readyPrefixDFA_accepts _ (ready_foldPrefix ad)).mp accepted"));
ck("same original parent closure",has(D(s,"readyPrefixDFA_closed"),"prefix_guard_original_closed L q ad selected"));
ck("same successor Ready",has(D(s,"readyPrefixDFA_closed"),"(readyPrefixDFA_accepts _ nextSelected.1).mpr nextSelected"));
ck("step Ready explicit",has(D(s,"readyPrefixDFA_step"),"(w : Word) (ready : Ready w)"));
ck("original step transport",has(D(s,"readyPrefixDFA_step"),"ready_step_accepted readyPrefixDFA readyPrefixDFA_closed ready accepted"));
ck("original Closed universal contract",has(D(T.core,"Closed"),"∀ L q, Admissible L q → M.accepts (foldPrefix L q) → M.accepts (foldPrefix (nextWidth q L) (nextColumns q L))"));
ck("guard alone not Safe",!has(clean(s),"Safe readyPrefixDFA"));
const ri=D(s,"original_ready_prefix_guard_restriction"),re=D(s,"original_exact_prefix_guard_restriction");
ck("intersection exact N*109744",has(ri,"∃ B : DFA (N * 109744)"));
ck("intersection supplied Safe M",has(ri,"intersection_safe M readyPrefixDFA safeM"));
ck("intersection supplied Closed M",has(ri,"intersection_closed M readyPrefixDFA closedM readyPrefixDFA_closed"));
ck("intersection seed",has(ri,"⟨seedM, readyPrefixDFA_seed⟩"));
ck("intersection subset",has(ri,"exact ((intersection_accepts M readyPrefixDFA w).mp accepted).1"));
ck("conditional equivalence",has(ri,"(∀ w : Word, Ready w → (B.accepts w ↔ M.accepts w ∧ PrefixGuard w))"));
ck("exact restriction ReadyM premise",has(re,"(readyM : ∀ w : Word, M.accepts w → Ready w)"));
ck("exact forward Ready same M",has(re,"(recognizes w (readyM w (subset w accepted))).mp accepted"));
ck("exact reverse Ready from PrefixGuard",has(re,"(recognizes w selected.2.1).mpr selected"));
ck("32 inherited originals",Object.keys(b.providers).length===32&&Object.entries(b.providers).every(([n,row])=>eq(p.providers[n],row)));
ck("two new original names",eq(Object.keys(p.providers).filter(n=>!b.providers[n]),["P196.OriginalArithmeticGuard.Product","P196.OriginalArithmeticGuard.Recognizer"]));
for(const[n,k]of[["P196.OriginalArithmeticGuard.Product","product"],["P196.OriginalArithmeticGuard.Recognizer","recognizer"],["P196.FoldedDFAMonitor.FinitePrefixCertificate.Core","core"],["P196.Drafts.Agent1Agent104MonitorVerification.Agent107DFA","dfa"],["P196.OriginalArithmeticGuard.Numeric","numeric"]])ck("original API source "+n,["bytes","sha256","git_blob"].every(f=>p.providers[n].source[f]===pins[k][f])&&Object.keys(p.providers[n].source).length===3);
ck("only exact pending parent",Object.keys(p.pending_providers).length===1&&eq(p.pending_providers[P],b.targets[0]));
ck("parent source peer pinned",pins.parentPeer.git_blob==="2123e428e9608d36a8f6b9f31c96af8958ca5f52"&&pins.parentSource.git_blob==="0b69b2ae164555159f4a9711818d9477fd186862");
const rows={...p.providers,...p.pending_providers,[M]:x},nodes=Object.keys(p.graph),top=p.topological_order;
ck("34+1+1 counts",p.provider_count===34&&p.pending_provider_count===1&&p.target_count===1&&p.node_count===36&&nodes.length===36);
ck("unique topological36",top.length===36&&new Set(top).size===36&&nodes.every(n=>top.includes(n)));
ck("exact target imports",eq([...s.matchAll(/^import (\S+)/gm)].map(m=>m[1]),x.imports));
ck("exact project graph",nodes.every(n=>eq(p.graph[n],rows[n].imports.filter(v=>v.startsWith("P196.")))));
const edges=nodes.reduce((z,n)=>z+p.graph[n].length,0);
ck("55 closed acyclic project edges",edges===55&&p.project_import_edges===55&&nodes.every(n=>p.graph[n].every(v=>nodes.includes(v)&&top.indexOf(v)<top.indexOf(n))));
const seen=new Set;function visit(n){if(seen.has(n))return;seen.add(n);for(const d of p.graph[n]??[])visit(d);}visit(M);
ck("all36 reachable",seen.size===36&&p.reachable_node_count===36);
ck("parent graph preserved",Object.entries(b.graph).every(([n,ds])=>eq(p.graph[n],ds)));
ck("native0/provider0/object0/ref0",p.native_actions===0&&p.provider_replays===0&&p.object_acquisitions===0&&p.ref_actions===0);
return {schema:"p196-ready-prefix-recognizer-distinct-source-peer-result-v1",status:"SOURCE_ONLY_UNCOMPILED",passed:out.filter(x=>x.pass).length,failed:out.filter(x=>!x.pass).length,checks:out};
}
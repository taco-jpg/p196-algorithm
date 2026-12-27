function compareFocused385(p) {
  const c=[];
  const stable=v=>v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(stable).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+stable(v[k])).join(",")+"}";
  const add=(id,pass,detail)=>c.push({id,pass:pass===true,detail});
  const eq=(id,a,b)=>add(id,stable(a)===stable(b),{actual:a,expected:b});
  const raw=k=>p.inputs[k].raw, val=k=>JSON.parse(raw(k)), pin=k=>p.inputs[k].pin;
  const plan=val("source_plan.json"),req=val("constructor_review_request.json"),api=val("source_review_request.json"),old=val("width2_construction.json"),cur=val("focused_construction.json"),neg=val("negative_literals.json");
  const focused=raw("AdaptiveThirdPrefixRegister0001.lean"),donor=raw("PersistentPrefixRegister0001.lean"),mod=raw("GenericLengthModulus.lean"),numeric=raw("numeric_candidate.lean"),ctor=raw("constructor.js");
  eq("request.plan",req.source_plan,plan);
  eq("request.status",req.required_status,"PASS_FOCUSED385_CURRENT_CONSTRUCTOR_AND_SOURCE");
  eq("request.no_execution_delegation",req.no_execution_delegation,true);eq("request.actual_tuple",req.actual_tuple,null);
  for(const [f,k] of [["constructor","constructor.js"],["numeric_lean","numeric_candidate.lean"],["parameterized_register_donor","PersistentPrefixRegister0001.lean"],["unchanged_length_modulus_source","GenericLengthModulus.lean"]])eq("plan.pin."+f,plan[f],pin(k));
  for(const f of ["bytes","sha256","git_blob"])eq("plan.structural."+f,plan.structural_lean[f],pin("AdaptiveThirdPrefixRegister0001.lean")[f]);
  eq("api.source",api.source,pin("AdaptiveThirdPrefixRegister0001.lean"));
  for(const f of ["bytes","sha256","git_blob"])eq("api.donor."+f,api.dependency[f],pin("PersistentPrefixRegister0001.lean")[f]);
  eq("api.donor_status",api.dependency.status,"SOURCE_ONLY_UNCOMPILED");eq("api.target_status",api.mathematical_status,"UNCOMPILED");eq("api.invocations",api.actual_invocations,0);
  eq("focused.import",focused.match(/^import (.+)$/m)[1],api.dependency.module);
  for(const [name,s] of [["donor",donor],["modulus",mod]])eq(name+".import",s.match(/^import (.+)$/m)[1],"P196.FoldedDFAMonitor.FinitePrefixCertificate.Core");
  const ns=focused.match(/^namespace (.+)$/m)[1];
  eq("api.print_order",[...focused.matchAll(/^#print axioms (\w+)$/gm)].map(m=>ns+"."+m[1]),api.required_public_endpoints);
  for(const e of api.required_public_endpoints)add("api.decl."+e,focused.includes("\ntheorem "+e.split(".").at(-1)),"Public source declaration, not an executed theorem.");
  for(const [name,s] of [["focused",focused],["donor",donor],["modulus",mod],["numeric",numeric]])add("source.no_holes."+name,!/\b(?:sorry|admit|sorryAx|native_decide)\b|^\s*(?:axiom|constant)\s/m.test(s),"No proof holes or native-decide shortcut in source.");
  const B=26n+994n*493n*11n*5817n,N=B*385n*3n,S=N*11n;
  for(const [id,a,b] of [["base",plan.inherited.trieCapacity,B],["old_base",old.inheritedTrieCapacity,B],["new_base",cur.inheritedTrieCapacity,B],["register_capacity",cur.inheritedRegisterCapacity,B*385n],["states",cur.states,N],["slots",cur.slotCount,S],["plan_states",plan.target.capacity,N],["plan_slots",plan.target.slots,S]])eq("capacity."+id,String(a),String(b));
  add("capacity.binary64",S<2n**53n,{slots:String(S),exclusive_bound:String(2n**53n)});
  eq("capacity.max_state",String(3n*(385n*(B-1n)+384n)+2n),String(N-1n));
  eq("capacity.max_slot",String(11n*(N-1n)+10n),String(S-1n));
  eq("tag184",20+19*8+12,184);eq("tag347",20+19*17+4,347);
  const int=n=>typeof n==="number"&&Number.isSafeInteger(n);
  const word=w=>w&&Object.keys(w).sort().join(",")==="center,pairs"&&Array.isArray(w.pairs)&&w.pairs.every(n=>int(n)&&n>=0&&n<19)&&(w.center===null||(int(w.center)&&w.center>=0&&w.center<=18&&w.center%2===0));
  const slot=w=>w.center===null?0:w.center/2+1;
  eq("slot.None",slot({center:null}),0);eq("slot.Some0",slot({center:0}),1);eq("slot.Some18",slot({center:18}),10);
  const ft=(t,w)=>w.pairs.length<3?t:t===184?([5,8].includes(w.pairs[2])?382:381):t===347?(w.pairs[2]===10?384:383):t;
  const project=t=>t<381?t:t<383?184:347;
  const olds=[...old.accepted.positives,...old.accepted.negatives],news=[...cur.accepted.positives,...cur.accepted.negatives.slice(0,old.accepted.negatives.length)];
  eq("transport.count",news.length,olds.length);eq("transport.report",cur.counters.retained_coordinate_transports,olds.length);
  const changed=new Set(["state","encodedSlot","prefixTag","twoPairState","additional_suppliers"]);
  olds.forEach((a,i)=>{
    const b=news[i],tag=ft(a.prefixTag,a.word),rs=385n*BigInt(a.trieState)+BigInt(tag),s=3n*rs+BigInt(a.lengthResidue);
    add("transport."+i,word(a.word)&&word(b.word)&&Object.keys(a).filter(k=>!changed.has(k)).every(k=>stable(a[k])===stable(b[k]))&&project(tag)===a.prefixTag&&b.oldPrefixTag===a.prefixTag&&b.prefixTag===tag&&String(b.registerState)===String(rs)&&String(b.state)===String(s)&&String(b.encodedSlot)===String(s*11n+BigInt(a.terminalSlot))&&stable(b.historical_width2)===stable({state:a.state,encodedSlot:a.encodedSlot,twoPairState:a.twoPairState}),{word:a.word,old_state:a.state,new_state:b.state,old_tag:a.prefixTag,new_tag:tag});
  });
  [...cur.accepted.positives,...cur.accepted.negatives].forEach((r,i)=>{
    add("coordinate."+i,word(r.word)&&int(r.state)&&r.state>=0&&BigInt(r.state)<N&&int(r.encodedSlot)&&r.encodedSlot>=0&&BigInt(r.encodedSlot)<S&&r.terminalSlot===slot(r.word)&&String(r.encodedSlot)===String(BigInt(r.state)*11n+BigInt(r.terminalSlot))&&int(r.trieState)&&r.trieState>=0&&BigInt(r.trieState)<B&&int(r.prefixTag)&&r.prefixTag>=0&&r.prefixTag<385&&int(r.lengthResidue)&&r.lengthResidue>=0&&r.lengthResidue<3&&String(r.state)===String(3n*(385n*BigInt(r.trieState)+BigInt(r.prefixTag))+BigInt(r.lengthResidue)),{word:r.word,state:r.state,slot:r.encodedSlot});
  });
  const negativeSource=raw("Negative018.lean"),catalog=new Map();
  for(const r of neg.rows){
    const line=negativeSource.split("\n").find(x=>x.startsWith("def "+r.row+" : "));
    const words=[...(line||"").matchAll(/⟨\s*(\[[^\]]*\])\s*,\s*(none|some\s+\d+)\s*⟩/g)].map(m=>({pairs:JSON.parse(m[1]),center:m[2]==="none"?null:Number(m[2].trim().split(/\s+/)[1])}));
    eq("negative.literal."+r.row,r.words,words);
    add("negative.endpoint."+r.row,negativeSource.includes("theorem "+r.row+"_checked :"),"Existing source endpoint only; no physical check.");
    words.forEach((w,i)=>catalog.set(stable(w),{row:r.row,member_index:i}));
  }
  eq("negative.source_pin",neg.source,pin("Negative018.lean"));eq("negative.unique",catalog.size,neg.unique_word_count);
  const oldWords=new Set(old.accepted.negatives.map(r=>stable(r.word))),newRows=cur.accepted.negatives.slice(old.accepted.negatives.length);
  eq("negative.new_rows",newRows.length,74);eq("negative.reported_new_evaluations",cur.counters.new_current_word_evaluations,newRows.length);
  newRows.forEach((r,i)=>{
    const s=catalog.get(stable(r.word));
    add("negative.supplier."+i,!!s&&!oldWords.has(stable(r.word))&&r.additional_suppliers.some(x=>x.row===s.row&&x.member_index===s.member_index&&x.checked_theorem==="Negative018."+s.row+"_checked"&&x.suffix_theorem==="NativeContinuation.badChain_all_rejected"),{word:r.word,supplier:s});
  });
  const ps=new Set(cur.accepted.positives.map(r=>r.encodedSlot)),nsSlots=new Set(cur.accepted.negatives.map(r=>r.encodedSlot));
  add("current.slot_consistency",[...ps].every(s=>!nsSlots.has(s)),"Saved slot data only; no transition evaluation.");
  eq("current.conflicts",cur.positiveNegativeConflicts,[]);eq("current.positives",cur.accepted.positives.length,11);eq("current.negatives",cur.accepted.negatives.length,257);
  const colors=[[381,382],[381,382],[383,384],[382,381],[382,184]];
  eq("alias.count",cur.observedAliasFamily.length,5);
  cur.observedAliasFamily.forEach((a,i)=>{
    const ta=ft(a.oldTag,a.acceptedWord),tb=ft(a.oldTag,a.physicalInput),oldr=BigInt(a.oldCommonState)/3n,t=oldr/381n,k=BigInt(a.oldCommonState)%3n;
    add("alias."+i,word(a.acceptedWord)&&word(a.physicalInput)&&stable([ta,tb])===stable(colors[i])&&a.oldTag===Number(oldr%381n)&&a.newTagA===ta&&a.newTagB===tb&&project(ta)===a.oldTag&&project(tb)===a.oldTag&&String(a.newStateA)===String(3n*(385n*t+BigInt(ta))+k)&&String(a.newStateB)===String(3n*(385n*t+BigInt(tb))+k)&&a.separated===true&&a.old_fallback_recomputed===false,{colors:colors[i],old_state:a.oldCommonState,new_states:[a.newStateA,a.newStateB]});
  });
  eq("alias.short",cur.observedAliasFamily[4].physicalInput.pairs,[8,12]);
  add("source.short_exact",focused.includes("(withFocusedThird M).start [8,12]) := by"),"Exact short word, no arbitrary suffix.");
  add("source.center_preservation",focused.includes("final s c := M.final (projectFocusedState s) c")&&mod.includes("final s c := M.final (projectState hm s) c"),"Original Option Nat center forwarded unchanged.");
  add("numeric.composition_order",numeric.includes("3 * (385 * PositiveTrieThirdProfileCandidate0001.step (project q) symbol +")&&numeric.includes("def project (q : Nat) : Nat := (q / 3) / 385"),"withLengthMod 3 outside withFocusedThird, not reversed.");
  add("constructor.packing",ctor.includes("return 3*(R*nextTrie+tagNext(tag,a))+(q%3+1)%3;"),"Exact current packing.");
  for(const k of ["physical_evaluations","old_product_replays","old_proof_replays"])eq("reported."+k,cur.counters[k],0);
  eq("current.Lean_status",cur.Lean_status,"UNCOMPILED");eq("current.full",cur.full_kernel_acceptance,false);eq("current.P196",cur.P196,"UNRESOLVED");
  return {schema:"p196.focused385.independent_current_comparisons.v1",status:c.every(x=>x.pass)?"PASS_SOURCE_AND_SAVED_DATA_BINDINGS":"FINDINGS_RETAINED",passed:c.filter(x=>x.pass).length,failed:c.filter(x=>!x.pass).length,checks:c,scope:{constructor_or_search_calls:0,word_run_calls:0,physical_calls:0,old_finite_proof_replays:0,Lean_or_kernel_calls:0},capacity:{trie:String(B),register:String(B*385n),states:String(N),slots:String(S)}};
}

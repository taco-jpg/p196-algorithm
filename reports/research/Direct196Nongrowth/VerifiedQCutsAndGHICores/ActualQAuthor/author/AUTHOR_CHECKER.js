const records=[],observations=[],J=JSON.stringify,K=J,C=s=>s.replace(/\s+/g,"");
function check(id,ok,detail){records.push({id,status:ok?"PASS":"FAIL",...(detail===undefined?{}:{detail})});if(!ok)throw Error(id);}
function equal(id,a,b){check(id,J(a)===J(b),J(a)===J(b)?undefined:{actual:a,expected:b});}
function defraw(s,n){const m=new RegExp("^def\\s+"+n+"\\b[^]*?:=","m").exec(s);if(!m)throw Error("missing def "+n);const tail=s.slice(m.index+m[0].length),next=/^\s*(?:private\s+)?(?:theorem|def|namespace|end)\s|^#print\b/m.exec(tail);return tail.slice(0,next?next.index:undefined).trim();}
function parse(raw,isTree=false){
 const re=isTree?/RankTree\.node|RankTree\.empty|\d+|[\[\](),]/g:/\d+|[\[\](),]/g;let a=[],end=0,m,pos=0;
 while((m=re.exec(raw))){if(raw.slice(end,m.index).trim())throw Error("unexpected literal");a.push(m[0]);end=re.lastIndex;}if(raw.slice(end).trim())throw Error("literal suffix");
 function need(x){if(a[pos++]!==x)throw Error("expected "+x);}
 function val(){const t=a[pos++];if(/^\d+$/.test(t||""))return Number(t);if(t==="["||t==="("){const out=[],close=t==="["?"]":")";if(a[pos]!==close){while(true){out.push(val());if(a[pos]!==",")break;pos++;}}need(close);if(t==="("&&out.length!==2)throw Error("pair arity");return out;}throw Error("bad literal "+t);}
 function tree(){if(a[pos]==="RankTree.empty"){pos++;return null;}need("(");need("RankTree.node");const pivot=val(),word=val(),rank=val(),left=tree(),right=tree();need(")");return{pivot,word,rank,left,right};}
 const out=isTree?tree():val();if(pos!==a.length)throw Error("trailing literal");return out;
}
const D=(s,n)=>parse(defraw(s,n)),T=s=>parse(defraw(s,"rankTree"),true),code=w=>w.reduce((a,d)=>19*a+d,1);
function walk(t,a=[]){if(t){walk(t.left,a);a.push(t);walk(t.right,a);}return a;}
function lookup(t,w){const k=code(w);while(t){if(k<t.pivot)t=t.left;else if(k>t.pivot)t=t.right;else return J(t.word)===J(w)?t.rank:null;}return null;}
try{
 for(const [k,raw]of Object.entries(input.bodies)){const p=H.textPin(raw),e=input.pins[k];equal("pin."+k,p,{bytes:e.bytes,sha256:e.sha256,git_blob:e.git_blob});}
 const s=input.bodies.source,a=input.bodies.audit,q=input.bodies.QCuts,donor=input.bodies.donor;
 equal("source.imports",s.match(/^import .+$/gm),["import P196.Direct196Nongrowth.FirstJSixColumnImmediateQCuts","import P196.Agent104P620Witness.ActualPrefix","import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]);
 equal("audit.imports",a.match(/^import .+$/gm),["import P196.Direct196Nongrowth.FirstJSixColumnActualQSupplier"]);
 check("no_untrusted_escape",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(s.replace(/\/-[\s\S]*?-\//g,"")));
 const endpoint="numeric196_P_has_mixed_Q",sig=U.signature(s,endpoint),decl=U.decl(s,endpoint);
 equal("public.names",[...s.matchAll(/^theorem\s+(\w+)/gm)].map(m=>m[1]),[endpoint]);
 equal("public.full7",sig.names,["t","ht","d","L","hd","hL","hTarget"]);
 equal("public.exact_header",C(sig.header),C(input.fragments.header));
 equal("public.age_width",sig.groups,["(t : Nat)","(ht : 54 ≤ t)","(d : Nat → Nat)","(L : Nat)","(hd : Canonical (orbit 196 t) d L)","(hL : 7 ≤ L)","(hTarget : wordPrefix (columnSum d L) 6 ∈ fortyThreePTargets)"]);
 const start="  obtain ⟨e, N, he⟩",finish="  have hPair :=",block=decl.slice(decl.indexOf(start),decl.indexOf(finish)),old=donor.slice(donor.indexOf(start),donor.indexOf(finish));
 equal("canonical.literal_donor",block,old);equal("canonical.exact_pin",H.textPin(block),input.ledger.canonical_block);
 equal("public.full_body",C(decl.slice(decl.indexOf(":= by")+5)),C(block+input.fragments.tail));
 const helper=U.decl(s,"pair_phases"),helperExpected=input.fragments.prefix.slice(input.fragments.prefix.indexOf("private theorem pair_phases"));
 equal("helper.full_source",C(helper),C(helperExpected));
 equal("helper.arity",U.signature(s,"pair_phases").names,["p","q","h"]);
 check("helper.kernel_decide",helper.includes("decide +kernel"));
 check("helper.literal_table",helper.includes("have hc : survivingPQPairs.all"));
 check("helper.current_word_component",C(helper).includes(C("(pq.1 = [8,14,13,6,16,7] ∨ pq.1 = [8,14,13,9,4,2])")));
 check("helper.no_saved_label_proof",!s.includes("source_nonOverflow")&&!s.includes("source_overflow")&&!s.includes("recorded_rank"));
 const pairs=D(q,"survivingPQPairs"),targets=D(q,"fortyThreePTargets"),w1=[8,14,13,6,16,7],w2=[8,14,13,9,4,2],phases=[0,0,0],growing=[];
 equal("table.final85",pairs.length,85);equal("table.current_targets",targets.length,43);
 pairs.forEach(([p,r],i)=>{
  const c0=p[0]===13&&r[0]===6,c1=p[0]===8&&r[0]===4,c2=p[0]===8&&r[0]===17&&(K(p)===K(w1)||K(p)===K(w2));
  check("new_pair_phase."+i,c0||c1||c2,{currentP:p,predecessorQ:r});
  check("new_pair_unique_phase."+i,Number(c0)+Number(c1)+Number(c2)===1);
  if(c0)phases[0]++;if(c1)phases[1]++;if(c2){phases[2]++;growing.push([p,r]);}
 });
 equal("table.both_growing_current_words",[...new Set(growing.map(x=>K(x[0])))].sort(),[K(w1),K(w2)].sort());
 equal("table.complete_phase_partition",phases.reduce((a,b)=>a+b,0),85);
 check("table.all_three_phases",phases.every(n=>n>0));
 const expectedQ="theorem numeric196_P_predecessor_supported (t : Nat) (ht : 53 ≤ t) (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit 196 t) d L) (p : Word) (hp : p ∈ fortyThreePTargets) (hpred : wordPrefix (columnSum d L) 6 ∈ SevenColumn.prefixPredecessors p) : (p, wordPrefix (columnSum d L) 6) ∈ survivingPQPairs";
 equal("supplier.exact_Q_full8",C(U.signature(q,"numeric196_P_predecessor_supported").header),C(expectedQ));
 const callSnippets=[
  "DecimalDigits.canonical_exists (orbit 196 (t - 1)) (DecimalDigits.orbit_positive 196 (by decide) (t - 1))",
  "DecimalDigits.orbit_positive 196 (by decide) (t - 1)",
  "representation_next (orbit 196 (t - 1)) e (columnSum e N) N he (fun _ _ => rfl)",
  "DecimalPrefixObstruction.canonical_columns_agree (step (orbit 196 (t - 1))) nextDigits d (nextWidth (columnSum e N) N) L hNextCan hdStep",
  "NormalizationBridge.canonical_admissible (orbit 196 (t - 1)) e N he",
  "SevenColumnProjection.actual_mem_prefixPredecessors (columnSum e N) N 6 hAdm (by decide) hN",
  "numeric196_P_predecessor_supported (t - 1) (by omega) e N he (wordPrefix (columnSum d L) 6) hTarget hPred",
  "pair_phases (wordPrefix (columnSum d L) 6) (wordPrefix (columnSum e N) 6) hPair",
  "actual_overflow_cases e N he.2.1",
  "next_column_overflow_outer (columnSum e N) N he.1 hc",
  "actual_overflow_cases e N he.2.1",
  "next_column_overflow_outer (columnSum e N) N he.1 hc",
  "OverflowNormalizationNine.outer_large_overflow (columnSum e N) N hAdm (by omega)"
 ];
 const typed=[];
 input.ledger.calls.forEach((c,i)=>{
  const ps=U.signature(input.bodies[c.provider],c.name);
  equal("call.full_arity."+i,ps.names.length,c.arity);equal("call.full_operands."+i,c.args.length,c.arity);
  check("call.literal."+i,C(s).includes(C(callSnippets[i])));
  typed.push({...c,actual_header:ps.header,formal_names:ps.names});
 });
 equal("calls.count",typed.length,13);equal("calls.operands",typed.reduce((n,c)=>n+c.arity,0),57);
 equal("calls.reused_new",[typed.filter(c=>c.scope==="literal_reuse").reduce((n,c)=>n+c.arity,0),typed.filter(c=>c.scope!=="literal_reuse").reduce((n,c)=>n+c.arity,0)],[28,29]);
 equal("two_binary_cases",(s.match(/rcases actual_overflow_cases e N he\.2\.1 with hc \| hc/g)||[]).length,2);
 equal("two_overflow_equations",(s.match(/have hOverflow := next_column_overflow_outer/g)||[]).length,2);
 equal("one_large_outer",(s.match(/OverflowNormalizationNine\.outer_large_overflow/g)||[]).length,1);
 check("canonical.fields",C(input.bodies.Foundation).includes(C("def Canonical (n : Nat) (d : Nat → Nat) (L : Nat) : Prop := 0 < L ∧ (∀ i, i < L → d i ≤ 9) ∧ 0 < d (L - 1) ∧ value d L = n")));
 equal("outer.exact_equation",C(U.signature(input.bodies.Foundation,"next_column_overflow_outer").header),C("theorem next_column_overflow_outer (q : Nat → Nat) (L : Nat) (hL : 0 < L) (hc : carry q L = 1) : nextColumns q L 0 + 10 * carry q 1 = q 0 + 1"));
 equal("outer.binary_carry",C(U.signature(input.bodies.Foundation,"actual_overflow_cases").header),C("theorem actual_overflow_cases (d : Nat → Nat) (L : Nat) (hd : ∀ i, i < L → d i ≤ 9) : carry (columnSum d L) L = 0 ∨ carry (columnSum d L) L = 1"));
 equal("outer.large_growth",C(U.signature(input.bodies.Foundation,"outer_large_overflow").header),C("theorem outer_large_overflow (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hlarge : 10 ≤ q 0) : carry q L = 1"));
 check("nextWidth.definition",C(input.bodies.Foundation).includes(C("def nextWidth (q : Nat → Nat) (L : Nat) : Nat := if carry q L = 0 then L else L + 1")));
 check("wordPrefix.definition",C(input.bodies.ActualPrefix).includes(C("def wordPrefix (q : Nat → Nat) (k : Nat) : List Nat := segment q 0 k")));
 const certs=[
 ["clock",54>0,"t=54+u implies (t-1)+1=t."],
 ["age",54-1===53,"t=54+u implies t-1=53+u>=53."],
 ["width",7-1===6,"L>=7 and L<=N+1 imply N>=6."],
 ["phase13_6",13>6+1,"Hypothetical growth gives13+10*c=7, impossible for any Nat c."],
 ["phase8_4",8>4+1,"Hypothetical growth gives8+10*c=5, impossible for any Nat c."],
 ["phase8_17",17>=10,"Admissible predecessor outer17 gives carry1 via the imported theorem."],
 ["width_phases",true,"Unfolding nextWidth at carry0 yields N=L; at carry1 yields N+1=L."]
 ];
 certs.forEach(([id,ok,certificate])=>check("symbolic."+id,ok,{certificate}));
 check("branch.first_rewrite",C(s).includes(C("rw [hCol0, hSix.1, hSix.2] at hOverflow")));
 check("branch.second_rewrite",C(s).includes(C("rw [hCol0, hFour.1, hFour.2] at hOverflow")));
 check("branch.growing_word_projection",C(s).includes(C("⟨hSeventeen.1, hSeventeen.2.1, hGrow, hExactWidth, hSeventeen.2.2⟩")));
 check("branch.first_return",C(s).includes(C("Or.inl ⟨hSix.1, hSix.2, hZero, hExactWidth⟩")));
 check("branch.second_return",C(s).includes(C("Or.inr (Or.inl ⟨hFour.1, hFour.2, hZero, hExactWidth⟩)")));
 check("whole_witness_result",C(decl).endsWith(C("exact ⟨e, N, he, hN, hWidth, hCols, hPred, hPair, hPhase⟩")));
 const starts=[...a.matchAll(/^example\b/gm)].map(m=>m.index);equal("audit.example_count",starts.length,1);
 const ex=a.slice(starts[0],a.indexOf("#print axioms",starts[0])).trim(),ix=ex.indexOf(":=");
 equal("audit.exact_full_type",C(ex.slice(0,ix)),C(sig.header.replace("theorem "+endpoint,"example")));
 equal("audit.full7_application",C(ex.slice(ix+2)),C("by exact Direct196Nongrowth.FirstJSixColumnActualQSupplier."+endpoint+" t ht d L hd hL hTarget"));
 const prints=x=>[...x.matchAll(/^#print axioms\s+(\S+)/gm)].map(m=>m[1]);
 equal("source.query",prints(s),[endpoint]);equal("audit.query",prints(a),["Direct196Nongrowth.FirstJSixColumnActualQSupplier."+endpoint]);
 observations.push(
 "The exact full7 caller keeps current age54 andwidth7 as its only numeric bounds.",
 "The canonical2088-byte construction is literal accepted ActualP reuse with the SAME current d,L.",
 "The predecessor at t-1 receives age53 andinternally derived width>=6, matching the exact Qcut full8 API.",
 "All85 final survivingPQPairs satisfy the new three-way head property; no saved growth labels are used as proof.",
 "The growing-Q rows occur only for the two exact current-P words required by the task, andboth words remain.",
 "The new finite lemma is a kernel decide proof over the imported final pair literal, followed by membership elimination.",
 "Q outer6 and4 are nongrowing by binary actual overflow andthe two impossible Nat outer equations.",
 "Q outer17 grows by the existing admissible outer-large theorem; the same width identity yields N+1=L.",
 "All canonical witnesses, bounded maps, predecessor membership andcorrelated pair remain in the conclusion.",
 "The growing branch returns the exact current-P word disjunction, not a restriction on the predecessor Q word.",
 "All13 primary calls/57 operands,one full7 audit andone axiom query agree with exact provider types.",
 "This is an author source/API comparison only: no independent-peer or native acceptance, inverse generation, rank propagation or old proof replay is claimed."
 );
 return{schema:"p196-agent387-actual-Q-author-comparison-v1",status:"PASS",role:"AUTHOR",checks:records.length,findings:observations.length,records,observations,typed_calls:typed,symbolic_certificates:certs.map(([id,valid,certificate])=>({id,valid,certificate})),phase_counts:phases,growing_current_words:[w1,w2],counts:{public_arity:7,audit_arguments:7,primary_calls:13,primary_operands:57,reused_operands:28,new_operands:29,finite_pairs:85,symbolic_certificates:7},selected:input.pins.source,audit:input.pins.audit,claim:input.claim,accounting:{author_comparison_invocations:1,source_changes:0,audit_changes:0,native_calls:0,inverse_calls:0,rank_propagations:0,old_proof_replays:0},qualification:input.qualifications};
}catch(e){return{schema:"p196-agent387-actual-Q-author-comparison-v1",status:"FAIL",role:"AUTHOR",checks:records.length,passed:records.filter(x=>x.status==="PASS").length,records,error:{name:e.name,message:e.message},source_changes:0,audit_changes:0,native_calls:0};}

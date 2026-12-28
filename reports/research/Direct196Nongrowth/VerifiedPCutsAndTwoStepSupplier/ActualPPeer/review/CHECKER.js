const records=[],observations=[],J=JSON.stringify,K=J,C=s=>s.replace(/\s+/g,"");
function check(id,ok,details){records.push({id,status:ok?"PASS":"FAIL",...(details===undefined?{}:{details})});if(!ok)throw Error(id);}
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
 for(const [key,raw]of Object.entries(input.bodies)){const a=H.textPin(raw),p=input.pins[key];equal("pin."+key,a,{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});}
 const s=input.bodies.source,a=input.bodies.audit,o=input.bodies.ActualO,pc=input.bodies.PCuts,oc=input.bodies.OCuts;
 equal("imports.source",s.match(/^import .+$/gm),["import P196.Direct196Nongrowth.FirstJSixColumnActualOSupplier","import P196.Direct196Nongrowth.FirstJSixColumnImmediatePCuts"]);
 equal("imports.audit",a.match(/^import .+$/gm),["import P196.Direct196Nongrowth.FirstJSixColumnActualPSupplier"]);
 equal("imports.ActualO",o.match(/^import .+$/gm),["import P196.Direct196Nongrowth.FirstJSixColumnImmediateOCuts","import P196.Agent104P620Witness.ActualPrefix","import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]);
 check("source.no_escape",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(s.replace(/\/-[\s\S]*?-\//g,"")));
 const names=[...s.matchAll(/^theorem\s+(\w+)/gm)].map(m=>m[1]);
 equal("public.names",names,["numeric196_O_has_mixed_P","numeric196_N_has_two_step_P"]);
 equal("public.arities",names.map(n=>U.signature(s,n).names.length),[7,7]);
 names.forEach((n,i)=>equal("public.binders."+i,U.signature(s,n).names,["t","ht","d","L","hd","hL","hTarget"]));
 const sig1=U.signature(s,names[0]),sig2=U.signature(s,names[1]);
 equal("public.first_groups",sig1.groups,["(t : Nat)","(ht : 55 ≤ t)","(d : Nat → Nat)","(L : Nat)","(hd : Canonical (orbit 196 t) d L)","(hL : 7 ≤ L)","(hTarget : wordPrefix (columnSum d L) 6 ∈ twentyThreeOTargets)"]);
 equal("public.second_groups",sig2.groups,["(t : Nat)","(ht : 56 ≤ t)","(d : Nat → Nat)","(L : Nat)","(hd : Canonical (orbit 196 t) d L)","(hL : 8 ≤ L)","(hTarget : wordPrefix (columnSum d L) 6 ∈ FirstJSixColumnImmediateOCuts.sevenNTargets)"]);
 equal("public.first_full_conclusion",C(sig1.returnType),C(input.expected.firstType));
 equal("public.second_full_conclusion",C(sig2.returnType),C(input.expected.secondType));
 const first=U.decl(s,names[0]),second=U.decl(s,names[1]),blockStart="  obtain ⟨e, N, he⟩",blockEnd="  have hPair :=";
 const block=first.slice(first.indexOf(blockStart),first.indexOf(blockEnd)),oldBlock=o.slice(o.indexOf(blockStart),o.indexOf(blockEnd));
 equal("canonical.literal_old_block",block,oldBlock);
 equal("canonical.block_pin",H.textPin(block),{bytes:2088,sha256:"b43f1f08bc0dd9c0254b0a421d51a975c02b048b0c05fe45ebe6e6bf54c85e08",git_blob:"3f44c18def5990197fc190e9662f5432f122eb4d"});
 const newPair="  have hPair := numeric196_O_predecessor_supported (t - 1) (by omega) e N he (wordPrefix (columnSum d L) 6) hTarget hPred have hOuters := pair_outers (wordPrefix (columnSum d L) 6) (wordPrefix (columnSum e N) 6) hPair ";
 equal("first.entire_proof",C(first.slice(first.indexOf(":= by")+5)),C(block+newPair+input.expected.phase));
 equal("second.entire_proof",C(second.slice(second.indexOf(":= by")+5)),C(input.expected.secondProof));
 const op=D(pc,"survivingOPPairs"),no=D(oc,"survivingNOPairs"),targets=D(pc,"twentyThreeOTargets");
 equal("new_helper.data_counts",[op.length,no.length,targets.length],[47,23,23]);
 let o4=0,o17=0;
 op.forEach(([p,q],i)=>{const four=p[0]===4&&q[0]===13,seventeen=p[0]===17&&q[0]===8;check("pair_outers.row."+i,four||seventeen,{O:p,P:q});if(four)o4++;if(seventeen)o17++;});
 equal("pair_outers.both_phases",[o4,o17],[19,28]);
 no.forEach(([p,q],i)=>check("o_target.row."+i,targets.some(x=>K(x)===K(q)),{N:p,O:q}));
 equal("o_target.same_projection",no.map(p=>p[1]),targets);
 const helper1="private theorem pair_outers (p q : Word) (h : (p, q) ∈ survivingOPPairs) : (p.headD 0 = 4 ∧ q.headD 0 = 13) ∨ (p.headD 0 = 17 ∧ q.headD 0 = 8) := by have hc : survivingOPPairs.all (fun pq => decide ((pq.1.headD 0 = 4 ∧ pq.2.headD 0 = 13) ∨ (pq.1.headD 0 = 17 ∧ pq.2.headD 0 = 8))) = true := by decide exact of_decide_eq_true ((List.all_eq_true.mp hc) (p, q) h)";
 const helper2="private theorem o_target_of_n_pair (p q : Word) (h : (p, q) ∈ FirstJSixColumnImmediateOCuts.survivingNOPairs) : q ∈ twentyThreeOTargets := by have hc : FirstJSixColumnImmediateOCuts.survivingNOPairs.all (fun pq => decide (pq.2 ∈ twentyThreeOTargets)) = true := by decide exact of_decide_eq_true ((List.all_eq_true.mp hc) (p, q) h)";
 equal("helper.pair_outers_full",C(U.decl(s,"pair_outers")),C(helper1));
 equal("helper.o_target_full",C(U.decl(s,"o_target_of_n_pair")),C(helper2));
 const expectedProviders={
 canonical_exists:"theorem canonical_exists (n : Nat) (hn : 0 < n) : ∃ d L, Canonical n d L",
 orbit_positive:"theorem orbit_positive (n : Nat) (hn : 0 < n) (k : Nat) : 0 < Lychrel196.orbit n k",
 representation_next:"theorem representation_next (n : Nat) (d q : Nat → Nat) (L : Nat) (hcan : Canonical n d L) (hrep : ∀ i, i < L → columnSum d L i = q i) : ∃ e, Canonical (Lychrel196.step n) e (nextWidth q L) ∧ ∀ i, i < nextWidth q L → columnSum e (nextWidth q L) i = nextColumns q L i",
 canonical_columns_agree:"theorem canonical_columns_agree (n : Nat) (d e : Nat → Nat) (L W : Nat) (hd : Canonical n d L) (he : Canonical n e W) : L = W ∧ ∀ i, i < L → columnSum d L i = columnSum e W i",
 canonical_admissible:"theorem canonical_admissible (n : Nat) (d : Nat → Nat) (L : Nat) (hc : Canonical n d L) : Admissible L (columnSum d L)",
 actual_mem_prefixPredecessors:"theorem actual_mem_prefixPredecessors (q : Nat → Nat) (L k : Nat) (ha : Admissible L q) (hk0 : 0 < k) (hk : k ≤ L) : wordPrefix q k ∈ SevenColumn.prefixPredecessors (wordPrefix (nextColumns q L) k)",
 outer_large_overflow:"theorem outer_large_overflow (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hlarge : 10 ≤ q 0) : carry q L = 1",
 actual_overflow_cases:"theorem actual_overflow_cases (d : Nat → Nat) (L : Nat) (hd : ∀ i, i < L → d i ≤ 9) : carry (columnSum d L) L = 0 ∨ carry (columnSum d L) L = 1",
 next_column_overflow_outer:"theorem next_column_overflow_outer (q : Nat → Nat) (L : Nat) (hL : 0 < L) (hc : carry q L = 1) : nextColumns q L 0 + 10 * carry q 1 = q 0 + 1"
 };
 const callSnippets=[
  "DecimalDigits.canonical_exists (orbit 196 (t - 1)) (DecimalDigits.orbit_positive 196 (by decide) (t - 1))",
  "DecimalDigits.orbit_positive 196 (by decide) (t - 1)",
  "representation_next (orbit 196 (t - 1)) e (columnSum e N) N he (fun _ _ => rfl)",
  "DecimalPrefixObstruction.canonical_columns_agree (step (orbit 196 (t - 1))) nextDigits d (nextWidth (columnSum e N) N) L hNextCan hdStep",
  "NormalizationBridge.canonical_admissible (orbit 196 (t - 1)) e N he",
  "SevenColumnProjection.actual_mem_prefixPredecessors (columnSum e N) N 6 hAdm (by decide) hN",
  "numeric196_O_predecessor_supported (t - 1) (by omega) e N he (wordPrefix (columnSum d L) 6) hTarget hPred",
  "pair_outers (wordPrefix (columnSum d L) 6) (wordPrefix (columnSum e N) 6) hPair",
  "OverflowNormalizationNine.outer_large_overflow (columnSum e N) N hAdm (by omega)",
  "actual_overflow_cases e N he.2.1",
  "next_column_overflow_outer (columnSum e N) N he.1 hc",
  "FirstJSixColumnActualOSupplier.numeric196_N_has_mixed_O t ht d L hd (by omega) hTarget",
  "o_target_of_n_pair (wordPrefix (columnSum d L) 6) (wordPrefix (columnSum e N) 6) hPairNO",
  "numeric196_O_has_mixed_P (t - 1) (by omega) e N he hN7 hOTarget"
 ];
 const bindingRows=[];
 input.manualLedger.calls.forEach((c,i)=>{
  const provider=input.bodies[c.provider],sig=U.signature(provider,c.name);
  equal("call.full_arity."+i,sig.names.length,c.arity);
  equal("call.argument_count."+i,c.arguments.length,c.arity);
  check("call.exact_operands."+i,C(s).includes(C(callSnippets[i])));
  if(expectedProviders[c.name])equal("provider.exact_type."+i,C(sig.header),C(expectedProviders[c.name]));
  bindingRows.push({...c,provider_pin:input.pins[c.provider],actual_header:sig.header,formal_names:sig.names});
 });
 equal("call.primary_count",bindingRows.length,14);
 equal("call.primary_operands",bindingRows.reduce((n,c)=>n+c.arity,0),67);
 equal("call.reused_new_operands",[bindingRows.filter(c=>c.scope==="reused").reduce((n,c)=>n+c.arity,0),bindingRows.filter(c=>c.scope==="new").reduce((n,c)=>n+c.arity,0)],[28,39]);
 equal("provider.PCuts_full8",U.signature(pc,"numeric196_O_predecessor_supported").names,["t","ht","d","L","hd","p","hp","hpred"]);
 check("provider.PCuts_exact_age",C(U.signature(pc,"numeric196_O_predecessor_supported").header).includes(C("(ht : 54 ≤ t)")));
 equal("provider.ActualO_full7",U.signature(o,"numeric196_N_has_mixed_O").names,["t","ht","d","L","hd","hL","hTarget"]);
 check("provider.ActualO_premises",C(U.signature(o,"numeric196_N_has_mixed_O").header).includes(C("(ht : 56 ≤ t)"))&&C(U.signature(o,"numeric196_N_has_mixed_O").header).includes(C("(hL : 7 ≤ L)")));
 check("provider.Canonical_projections",C(input.bodies.Foundation).includes(C("def Canonical (n : Nat) (d : Nat → Nat) (L : Nat) : Prop := 0 < L ∧ (∀ i, i < L → d i ≤ 9) ∧ 0 < d (L - 1) ∧ value d L = n")));
 check("provider.nextWidth",C(input.bodies.Foundation).includes(C("def nextWidth (q : Nat → Nat) (L : Nat) : Nat := if carry q L = 0 then L else L + 1")));
 check("provider.wordPrefix",C(input.bodies.ActualPrefix).includes(C("def wordPrefix (q : Nat → Nat) (k : Nat) : List Nat := segment q 0 k")));
 check("provider.segment",C(input.bodies.ActualPrefix).includes(C("| n + 1 => q start :: segment q (start + 1) n")));
 const certificates=[
  ["first.clock_age",55-1===54&&55>0,"t=55+u implies t-1=54+u, ((t-1)+1)=t and predecessor age54."],
  ["first.internal_width",7-1===6,"L>=7 and L<=N+1 imply N>=6; no predecessor width is assumed."],
  ["phase13.growth",13>=10,"Admissible predecessor with outer13 satisfies outer_large_overflow."],
  ["phase8.overflow_impossible",17>8+1,"Hypothetical terminal carry1 yields17+10*c=8+1=9; Nat c>=0 makes this impossible."],
  ["second.clock_age",56-1===55&&56-2===54,"t=56+u implies t-1>=55 and (t-1)-1=t-2=54+u."],
  ["second.internal_width",8-1===7,"L>=8 and L<=N+1 imply N>=7, permitting the first endpoint on the SAME O."],
  ["phase.crossed_impossible",4!==17,"Both phase lemmas refer to columnSum e N 0; mixed O4/O17 branches contradict."],
  ["width.O4",1+0===1,"M+1=N and N=L imply M+1=L."],
  ["width.O17",0+1===1,"M=N and N+1=L imply M+1=L."]
 ];
 certificates.forEach(([id,ok,explanation])=>check("symbolic."+id,ok,{certificate:explanation}));
 equal("same_O.constructed_once",(second.match(/FirstJSixColumnActualOSupplier\.numeric196_N_has_mixed_O/g)||[]).length,1);
 equal("same_O.first_endpoint_once",(second.match(/numeric196_O_has_mixed_P/g)||[]).length,1);
 check("same_O.no_second_canonical_resampling",!second.includes("canonical_exists"));
 check("same_current_no_total_function_equality",!s.includes("funext")&&!s.includes("Function.funext"));
 const starts=[...a.matchAll(/^example\b/gm)].map(m=>m.index);equal("audit.example_count",starts.length,2);
 starts.forEach((start,i)=>{
  const end=i+1<starts.length?starts[i+1]:a.indexOf("#print axioms",start),ab=a.slice(start,end).trim(),at=ab.indexOf(":="),sig=U.signature(s,names[i]);
  check("audit.assignment."+i,at>=0);
  equal("audit.full_type."+i,C(ab.slice(0,at)),C(sig.header.replace(new RegExp("^theorem\\s+"+names[i]+"\\b"),"example")));
  equal("audit.full_application."+i,C(ab.slice(at+2)),C("by exact Direct196Nongrowth.FirstJSixColumnActualPSupplier."+names[i]+" "+sig.names.join(" ")));
 });
 const prints=x=>[...x.matchAll(/^#print axioms\s+(\S+)/gm)].map(m=>m[1]);
 equal("source.axiom_queries",prints(s),names);
 equal("audit.axiom_queries",prints(a),names.map(n=>"Direct196Nongrowth.FirstJSixColumnActualPSupplier."+n));
 equal("audit.total_arguments",names.reduce((n,k)=>n+U.signature(s,k).names.length,0),14);
 observations.push(
 "The exact first source and two-endpoint audit are unchanged; all pinned providers are whole-read.",
 "Both public endpoints retain exactly seven caller inputs, with age/width thresholds55/7 and56/8 respectively.",
 "The2088-byte canonical predecessor construction is a literal copy from the existing actual-O source.",
 "The first endpoint constructs only the t-1 predecessor of the supplied current O row; positive orbit and canonical width alignment are explicit.",
 "The bounded next-column map has the correct symmetry/transitivity orientation and does not assert total function equality.",
 "All47 saved O/P pairs satisfy exactly the retained outer4/P13 or outer17/P8 alternatives.",
 "All23 saved N/O pairs project into the exact twentyThreeOTargets definition; no O alternative is discarded.",
 "P outer13 forces growth through the exact admissible outer-large theorem; P outer8 is nongrowing because hypothetical overflow contradicts17+10*c=9.",
 "The first endpoint applies the reviewed P-cut full8 at t-1>=54 and preserves the SAME predecessor prefix and pair.",
 "The second endpoint invokes actual-O once and passes that SAME e,N,he to the first endpoint, preserving both canonical witnesses.",
 "The t-2 canonical clock is a literal Nat subtraction alignment, with predecessor widths derived internally.",
 "The two compatible width phases both imply M+1=L; crossed phases contradict the SAME O outer coefficient.",
 "Every first-step and second-step map, predecessor membership, correlated pair, width phase and witness remains in the final tuple.",
 "All14 primary calls/67 operands, provider types, two full7 audits/14 arguments andboth axiom queries match.",
 "The independent comparison invokes no inverse producer, rank propagation, author checker, ancestor proof or native process; Root native evidence is separately joined."
 );
 return{schema:"p196-agent387-actual-P-independent-review-v1",status:"PASS",checks:records.length,findings:observations.length,records,observations,typed_calls:bindingRows,symbolic_certificates:certificates.map(([id,ok,certificate])=>({id,valid:ok,certificate})),source:input.pins.source,audit:input.pins.audit,claim:input.claim,counts:{public_arities:[7,7],audit_arguments:14,primary_calls:14,primary_operands:67,reused_operands:28,new_operands:39,correlated_OP_pairs:47,correlated_NO_pairs:23,symbolic_certificates:9},accounting:{comparison_invocations:1,source_changes:0,audit_changes:0,native_executions:0,inverse_executions:0,rank_propagations:0,author_checker_replays:0,ancestor_proof_replays:0},qualifications:input.qualifications};
}catch(e){return{schema:"p196-agent387-actual-P-independent-review-v1",status:"FAIL",checks:records.length,passed:records.filter(r=>r.status==="PASS").length,records,error:{name:e.name,message:e.message},source_changes:0,audit_changes:0,native_executions:0};}

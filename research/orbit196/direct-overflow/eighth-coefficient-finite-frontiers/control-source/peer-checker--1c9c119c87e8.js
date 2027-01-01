return function review(I,H){
"use strict";
const checks=[];const eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y);const norm=s=>s.replace(/\s+/g," ").trim();
function ck(name,test){checks.push({name,pass:!!test});}
function pinEq(x,y){return ["bytes","sha256","git_blob"].every(k=>x[k]===y[k]);}
function header(s,marker){const i=s.indexOf(marker);if(i<0)throw Error("Missing declaration "+marker);const j=s.indexOf(":=",i);if(j<0)throw Error("Missing value delimiter "+marker);return s.slice(i+marker.length,j).trim();}
function imports(s){return [...s.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]);}
for(const [name,a] of Object.entries(I.selected))ck("selected "+name+" complete identity",pinEq(H.pin(a.body),a.pin));
for(const [name,a] of Object.entries(I.originals))ck("original API "+name+" complete identity",pinEq(H.pin(a.body),a.pin));
ck("author packet complete identity",pinEq(H.pin(I.author_packet.body),I.author_packet.pin));
const P=JSON.parse(I.selected.Plan.body),B=JSON.parse(I.originals.ParentPlan.body),T=P.targets[0],PS=B.targets[0],pp=JSON.parse(I.originals.ParentPeer.body);
const s=I.selected.Source.body,f=I.selected.Full.body,a=I.selected.Imported.body;
const endpoint="Direct196Overflow.COneAOneG42PairedHistory.actual_g42_paired_history";
const short="actual_g42_paired_history",module="P196."+endpoint.slice(0,endpoint.lastIndexOf("."));
ck("target module",T.module===module);
ck("target complete source/audits",pinEq(T.source,I.selected.Source.pin)&&pinEq(T.audit,I.selected.Full.pin)&&pinEq(T.imported_audit,I.selected.Imported.pin));
ck("native status remains source-only",T.status==="SOURCE_ONLY_UNCOMPILED"&&T.object===null);
ck("parent source-only remains explicit",Object.keys(P.pending_providers).length===1&&P.pending_providers[PS.module].status==="SOURCE_ONLY_UNCOMPILED"&&P.pending_providers[PS.module].object===null);
ck("source imports exact",eq(imports(s),T.imports)&&eq(T.imports,["Lean",PS.module]));
ck("full import exact",eq(imports(f),[module]));
ck("imported audit import exact",eq(imports(a),[module]));
ck("complete theorem type source/full",header(s,"theorem "+short)===header(f,"example"));
ck("complete theorem type plan/source",T.contracts.length===1&&T.contracts[0].header===header(s,"theorem "+short));
const args="t n H J d h j canG canH canJ headG nextH nextJ mapH mapJ g7 g8";
ck("17 ordered public arguments",T.contracts[0].arguments===args&&args.split(" ").length===17&&f.includes(endpoint+" "+args));
ck("single target theorem/no new predicate",eq(T.theorem_endpoints,[endpoint])&&eq(T.definition_endpoints,[])&&T.full_theorem_count===1&&T.predicate_bodies===0);
ck("source exact axiom query",[...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]).join("")===short);
ck("imported check and axiom query",a.includes("#check "+endpoint)&&a.includes("#print axioms "+endpoint));
ck("full axiom query",f.includes("#print axioms "+endpoint));
ck("actual query contract1/0/2/1",eq(P.ordered_native_events,[1,0,2,1]));
const h=header(s,"theorem "+short),hn=norm(h);
for(const clause of I.port_contract)ck("same-row conclusion "+clause,hn.includes(norm(clause)));
for(const clause of ["(canG : Canonical (orbit 196 t) d n)","(canH : Canonical (orbit 196 (t-1)) h H)","(canJ : Canonical (orbit 196 (t-2)) j J)","(headG : wordPrefix (columnSum d n) 7=[10,15,1,16,7,16,2])","(nextH : nextWidth (columnSum h H) H=n)","(nextJ : nextWidth (columnSum j J) J=H)","(mapH : ∀ k,k<n → nextColumns (columnSum h H) H k=columnSum d n k)","(mapJ : ∀ k,k<H → nextColumns (columnSum j J) J k=columnSum h H k)","(g7 : columnSum d n 7=16)","(g8 : columnSum d n 8=2 ∨ columnSum d n 8=11)"])ck("caller retains "+clause,hn.includes(norm(clause)));
ck("no caller clock/room predicate added",!/\((?:clock|room|mask|growth|invariant)\s*:/.test(h));
ck("no replacement predecessor factory",!s.includes("previous_columns")&&!s.includes("previous_filtered")&&!/∃ [ehj]/.test(s));
ck("auxiliary canonical row used only for width",norm(s).includes("canonical_unique canG canU")&&/obtain ⟨u,W,canU,lower,upper⟩/.test(s));
ck("no new kernel enumeration",!s.includes("decide +kernel")&&!s.includes("List.range"));
ck("no sorry/admit/axiom declaration",!/\b(sorry|admit)\b|^axiom\s/m.test(s));
ck("no unsupported bare by_contra",!/\bby_contra\b/.test(s));
for(const [label,call,key,decl] of I.bindings){ck(label+" complete actual application",norm(s).includes(norm(call)));ck(label+" original defining declaration",I.originals[key].body.includes(decl));}
const aliases=[
["reuseG42History","P196.Direct196Overflow.COneAOneG42G47EighthLower","Direct196Overflow.COneAOneG42G47EighthLower","ParentSource",["room_of_head","raw_parent","filteredPredecessors","grandparent_ports_checked"]],
["reuseG42HistoryOriginal","P196.Direct196Overflow.ZeroGapASecondActual","Direct196Overflow.ZeroGapASecondActual","OriginalPrefix",["prefix_congr","take_prefix"]],
["reuseG42HistoryLift","P196.Direct196Overflow.EighthBoundaryLift","Direct196Overflow.EighthBoundaryLift","Lift",["growing_emission"]]
];
for(const [macro,owner,space,key,names] of aliases){ck(macro+" exact private module",s.includes("macro \""+macro+"[\"")&&s.includes("let supplier := \x60"+owner)&&s.includes("let space := \x60"+space));
for(const name of names)ck(macro+" original private "+name,new RegExp("private (?:theorem|def) "+name+"(?:\\s|\\()").test(I.originals[key].body));}
const apiHeaders=[
["Foundation","theorem carry_bounded","(q : Nat → Nat) (L : Nat) (hq : ∀ i, i < L → q i ≤ 18) : ∀ i, i ≤ L → carry q i ≤ 1"],
["Foundation","theorem folded_carry_transition","(q : Nat → Nat) (L i : Nat) (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) : carry q (i + 1) = (q i + carry q i) / 10 ∧ carry q (L - i) = (q i + carry q (L - 1 - i)) / 10"],
["Foundation","theorem folded_emission_no_overflow","(q : Nat → Nat) (L i : Nat) (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) (hc : carry q L = 0) : nextColumns q L i = (q i + carry q i) % 10 + (q i + carry q (L - 1 - i)) % 10"],
["Lift","private theorem growing_emission","(q : Nat → Nat) (n i : Nat) (ad : Admissible n q) (positive : 0<i) (inside : i<n) (one : carry q n=1) : nextColumns q n i = (q i+carry q i)%10+(q (i-1)+carry q (n-i))%10"],
["Canonical","theorem canonical_unique","{n : Nat} {d e : Nat → Nat} {L W : Nat} (hd : Canonical n d L) (he : Canonical n e W) : L = W ∧ ∀ i, i < L → d i = e i"],
["Clock","theorem actual_prefix_mem_from_two","(t L : Nat) (d : Nat → Nat) (can : Canonical (orbit 196 t) d L) (afterTwo : 2≤t) : 4≤L ∧ Mem Agent124.FwdW3.fset (wordPrefix (columnSum d L) 3)"],
["ActualPrefix","theorem actual_mem_prefixPredecessors","(q : Nat → Nat) (L k : Nat) (ha : Admissible L q) (hk0 : 0 < k) (hk : k ≤ L) : wordPrefix q k ∈ SevenColumn.prefixPredecessors (wordPrefix (nextColumns q L) k)"],
["FastInverse","theorem fastPrefixPredecessors_mem_iff","{p s : List Nat} : s ∈ fastPrefixPredecessors p ↔ s ∈ prefixPredecessors p"],
["OriginalPrefix","private theorem prefix_congr","(q r : Nat → Nat) (L k : Nat) (hk : k ≤ L) (h : ∀ i, i < L → q i = r i) : wordPrefix q k = wordPrefix r k"],
["OriginalPrefix","private theorem take_prefix","(q : Nat → Nat) (k j : Nat) (hj : j ≤ k) : (wordPrefix q k).take j = wordPrefix q j"]
];
for(const [key,decl,expected] of apiHeaders)ck("full original API "+decl,norm(header(I.originals[key].body,decl))===norm(expected));
ck("Mem means exact lookup isSome true",I.originals.Forward.body.includes("def Mem (t : CodeTree) (w : List Nat) : Prop := (lookupC t (wordCode w)).isSome = true"));
ck("parent filter uses same take3 lookup",norm(I.originals.ParentSource.body).includes(norm("(fastPrefixPredecessors w).filter fun v => (Agent124.CodeCert.lookupC Agent124.FwdW3.fset (SevenColumn.Certificate.wordCode (v.take 3))).isSome")));
ck("false branch uses exact G42 certificate",norm(I.originals.ParentSource.body).includes(norm("fastPrefixPredecessors [10,15,1,16,7,16,2] = [[5,7,10,17,13,7,11]]"))&&s.includes("(reuseG42History[grandparent_ports_checked]).1"));
ck("original grandparent ports8/17 retained",norm(I.originals.ParentSource.body).includes(norm("decide (w.getD 0 0=14 ∧ (w.getD 6 0=8 ∨ w.getD 6 0=17))) = true")));
const bits=[["h","H","adH","H-7"],["h","H","adH","H-8"],["j","J","adJ","6"],["j","J","adJ","J-7"],["j","J","adJ","J-8"],["h","H","adH","H-9"],["j","J","adJ","J-9"]];
for(const [d,n,ad,i] of bits){const ix=i==="6"?"6":"("+i+")";ck("carry bound exact "+d+"/"+i,norm(s).includes("carry_bounded (columnSum "+d+" "+n+") "+n+" "+ad+".2.2.1 "+ix+" (by omega)"));}
ck("H flat-mode width exact",s.includes("have exactH : H=n")&&s.includes("[nextWidth,zeroH,if_true] using nextH"));
ck("J growing-mode width exact",s.includes("have exactJ : J+1=H")&&s.includes("[nextWidth,oneJ,show ¬(1:Nat)=0 by decide,if_false] using nextJ"));
ck("same H emission rewrites at6/7/8",[6,7,8].every(i=>s.includes("mapH "+i+" (by omega)")));
ck("same J emission rewrites at7/8",[7,8].every(i=>s.includes("mapJ "+i+" (by omega)")));
ck("H flat-sixteen input is actual reverse7+emitted7",norm(s).includes(norm("flat_sixteen (columnSum h H 7) (carry (columnSum h H) (H-8)) bit8H reverse7H.symm emitted7H")));
ck("H flat-pair input includes caller G8",norm(s).includes(norm("flat_next_pair (columnSum h H 8) (carry (columnSum h H) (H-9)) (columnSum d n 8) bound8H bit9H reverse8H.symm emitted8H g8")));
ck("J8 bound from same reverse8",s.includes("have bound8J : columnSum j J 8≤9 := by omega"));
ck("final22 fields retain exact witness binding",norm(s).includes(norm("exact ⟨room,clock,headH,zeroH,exactH,oneJ,exactJ,j0,j6,j7,h7, low7H,far7H,low8H,far8H,low7J,far7J,low8J,far8J,triples,low9J,low9H⟩")));
ck("two new Nat helpers exact",norm(header(s,"private theorem flat_sixteen"))===norm("(a b : Nat) (bit : b≤1) (reverse : (a+b)/10=0) (emitted : 16=(a+1)%10+(a+b)%10) : a=7 ∧ b=1")&&norm(header(s,"private theorem flat_next_pair"))===norm("(a b z : Nat) (bound : a≤18) (bit : b≤1) (reverse : (a+b)/10=1) (emitted : z=a%10+(a+b)%10) (pair : z=2 ∨ z=11) : (a=11 ∧ b=0 ∧ z=2) ∨ (a=15 ∧ b=1 ∧ z=11)"));
ck("85 inherited provider names exact",eq(Object.keys(P.providers),Object.keys(B.providers))&&Object.keys(P.providers).length===85);
for(const [name,row] of Object.entries(P.providers)){ck("literal original provider "+name,eq(row,B.providers[name]));ck("original provider import graph "+name,eq(P.graph[name],row.imports));}
const pending=P.pending_providers[PS.module],withoutReview={...pending};delete withoutReview.source_review;
ck("pending parent row is literal original target",eq(withoutReview,PS));
ck("parent source/full/imported pins literal",pinEq(pending.source,I.originals.ParentSource.pin)&&pinEq(pending.source,pp.source)&&pinEq(pending.audit,pp.full)&&pinEq(pending.imported_audit,pp.imported));
ck("closed parent source peer preserved",pp.status==="CLOSED_SOURCE_API_ONLY"&&pp.failed===0&&pending.source_review.packet===I.originals.ParentPeer.pin.git_blob);
ck("accepted24c source identity",pinEq(P.providers["P196.Direct196Overflow.EighthBoundaryLift"].source,I.originals.Lift.pin));
ck("accepted9187 source identity",pinEq(P.providers["P196.Direct196Overflow.ActualPrefixFromTwo"].source,I.originals.Clock.pin));
ck("original Foundation identity",pinEq(P.providers["P196.Foundations.LychrelDigitSums"].source,I.originals.Foundation.pin));
ck("exact pending1 target1 counts",P.provider_count===85&&P.pending_provider_count===1&&P.target_count===1&&P.node_count===87);
const graph=P.graph,roots=new Set(P.standard_roots),nodes=Object.keys(graph);let edges=0;const seen=new Set();function visit(v){if(roots.has(v)||seen.has(v))return;seen.add(v);for(const q of graph[v]||[])visit(q);}visit(module);
for(const [v,ds] of Object.entries(graph)){edges+=ds.filter(x=>!roots.has(x)).length;ck("import closure "+v,ds.every(x=>roots.has(x)||nodes.includes(x)));}
ck("dependency graph87 all reachable",nodes.length===87&&seen.size===87&&P.reachable_node_count===87);
ck("dependency graph150 project edges",edges===150&&P.project_import_edges===150);
const order=P.topological_order;ck("topological exact node set",order.length===87&&new Set(order).size===87&&order.every(x=>nodes.includes(x)));
ck("topological parent precedes every consumer",Object.entries(graph).every(([v,ds])=>ds.every(x=>roots.has(x)||order.indexOf(x)<order.indexOf(v))));
ck("original graph preserved plus sole target edge",Object.entries(B.graph).every(([k,v])=>eq(v,P.graph[k]))&&eq(P.graph[module],["Lean",PS.module])&&nodes.length===Object.keys(B.graph).length+1);
ck("no object or execution credit",P.native_actions===0&&P.provider_replays===0&&P.object_acquisitions===0);
ck("independent static-only scope",Object.entries(I.scope).every(([k,v])=>k==="source_only"?v===true:v===0));
const failed=checks.filter(x=>!x.pass);
return {schema:"P196_G42_SAME_WITNESS_INDEPENDENT_PEER_CHECKS_V1",status:failed.length?"FINDINGS":"PASS_SOURCE_API_STATIC_CHECKS",checks:checks.length,passed:checks.length-failed.length,failed:failed.length,results:checks,scope:{new_inverse_evaluations:0,scalar_enumerations:0,native_calls:0,provider_calls:0,source_edits:0},qualification:"Actual text, source-contract, API-call and import-dependency comparisons. No scalar/inverse/orbit evaluation or native proof acceptance."};
};
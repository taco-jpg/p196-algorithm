return function runAuthorChecks(files){
 const {utf8,sha256}=(new Function(files["checks/hash_integrity.js"]))(),checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function ck(id,ok,detail){checks.push({id,pass:!!ok,detail});if(!ok)throw Error(id+": "+JSON.stringify(detail));}
 const J=JSON.parse,S=files["BTenFourFiveNineReturn.lean"],A=files["BTenFourFiveNineReturn.full1.audit.lean"],P=J(files["dependency_plan.json"]),B=J(files["reference/original138_plan.json"]),C=J(files["public_contract.json"]),D=J(files["predicate_contract.json"]),U=J(files["utility_attribution.json"]);
 ck("hash.empty",sha256("")==="e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855","functional vector");ck("hash.abc",sha256("abc")==="ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad","functional vector");
 for(const[label,body,pin]of[["source",S,P.target.source],["audit",A,P.target.audit],["old138",files["reference/original138_plan.json"],P.original_qualified_138_plan]]){
  ck(label+".bytes",utf8(body).length===pin.bytes,pin.bytes);ck(label+".sha256",sha256(body)===pin.sha256,pin.sha256);
 }
 const imports=[...S.matchAll(/^import (\S+)$/gm)].map(x=>x[1]);
 ck("imports",eq(imports,["Lean","P196.Direct196Overflow.BNineFourteenZeroExclusion","P196.Actual196BandP1EscapeRestriction"])&&eq(imports,P.target.imports),"pending9140 explicitly imported, acceptedEscape direct");
 ck("source.options",["set_option autoImplicit false","set_option Elab.async false","set_option maxHeartbeats 1000000"].every(x=>S.includes(x)&&A.includes(x)),"source/audit options");
 ck("source.no_admissions",!/\b(?:sorry|admit|unsafe|by_contra)\b/.test(S)&&!/^axiom\b/m.test(S),"no source admission or unprovided tactic");
 ck("public.one",eq([...S.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),[C.name]),"one public theorem");
 ck("public.literal",S.includes(C.header+" := by")&&P.target.theorem_endpoints[0].raw_type===C.raw_type,"whole public type");
 ck("public.guard_free",!/\((?:room|clock|h[ntLKR]|fourth|far|mode)\b/.test(C.raw_type),"only actual canonical witness and exacthead4");
 ck("audit.whole_type",A.includes("example"+C.raw_type+" :=\n  _root_.Direct196Overflow.BTenFourFiveNineReturn."+C.name+" t n d can head"),"full typed theorem example");
 ck("predicate.one",eq([...S.matchAll(/^def (\w+)/gm)].map(m=>m[1]),[D.name]),"one public predicate");
 ck("predicate.literal",S.includes("def "+D.name+" "+D.signature+" :=\n"+D.body)&&P.target.definition_endpoints[0].body===D.body,"whole predicate body literal");
 ck("predicate.audit_type",A.includes("example : Nat → Nat → (Nat → Nat) → Prop :=\n  _root_.Direct196Overflow.BTenFourFiveNineReturn."+D.name),"entire predicate type");
 ck("predicate.audit_body",A.includes("("+D.body.trim()+") := rfl"),"full disjunctive body parenthesized under equality");
 for(const n of[C.name,D.name]){ck(n+".source_print",S.includes("#print axioms Direct196Overflow.BTenFourFiveNineReturn."+n),"source print");ck(n+".audit_print",A.includes("#print axioms Direct196Overflow.BTenFourFiveNineReturn."+n),"audit print");}
 ck("audit.examples",([...A.matchAll(/^example\b/gm)]).length===3,"theorem type, predicate type, full rfl body");
 ck("audit.prints",([...A.matchAll(/^#print axioms /gm)]).length===2,"both endpoints");
 ck("source.single_previous_selection",([...S.matchAll(/ZeroGapASecondActual.previous_columns t n d/g)]).length===1,"same r/R selected exactly once");
 ck("source.old_room",S.includes("accepted10459Ten[actual_room_five_of_three] t n 10 4 5 d can head3"),"existing small width/clock supplier reused");
 ck("source.current_width8",S.includes("have room8 : 8≤n")&&S.includes("n=5 ∨ n=6 ∨ n=7")&&S.includes("adCurrent.2.2.2.2 3"),"current widths5/6 reflection and7 oddcenter");
 ck("source.predecessor_room7",S.includes("have roomR7 : 7≤R := by omega")&&S.includes("nextWidth q R≤R+1"),"own source room from actual width8");
 ck("source.own_clock",S.includes("actual_width_five_three (t-1) R r (by omega) canR")&&D.body.includes("3≤t-1"),"clock derived on selected actual source");
 ck("predicate.current_retained",D.body.startsWith("  Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 4=[10,4,5,9] ∧"),"current canonical/head retained");
 ck("predicate.width_time",D.body.includes("8≤n ∧ 4≤t")&&D.body.includes("7≤R ∧ 3≤t-1"),"no unproved width/time input");
 ck("predicate.fullmaps",D.body.includes("nextWidth (columnSum r R) R=n")&&D.body.includes("(∀ i, i<n → nextColumns (columnSum r R) R i=columnSum d n i)"),"whole actual map retained");
 ck("predicate.both_modes",D.body.includes("(R=n ∧ carry (columnSum r R) R=0")&&D.body.includes("(R+1=n ∧ carry (columnSum r R) R=1"),"both actual width/carry modes");
 ck("predicate.NG_full",D.body.includes("NoOverflow [10,4,5,9] (wordPrefix (columnSum r R) 4) 0 0"),"whole NG relation");
 ck("predicate.G_full",D.body.includes("OverflowTail [4,5,9] (segment (columnSum r R) 1 3) 9 0 1"),"whole growing tail including special outer9 low0");
 ck("predicate.NG_neutral",D.body.includes("∃ z, z<2 ∧ wordPrefix (columnSum r R) 4=[5,2,2,9+5*z]"),"sourcefourth9 and14 retained");
 ck("predicate.G_final_bit",D.body.includes("∃ f, f<2 ∧ wordPrefix (columnSum r R) 4=[9,14,9,18]")&&D.body.includes("carry (columnSum r R) (R-4)=f"),"free actual final far bit");
 const ngPart=D.body.slice(D.body.indexOf("∃ z"),D.body.indexOf(") ∨")),gPart=D.body.slice(D.body.indexOf("∃ f"));
 for(let i=1;i<=4;i++){ck("predicate.NG.cut"+i,ngPart.includes("actualState R (columnSum r R) "+i+"="),"NG cut");ck("predicate.G.cut"+i,gPart.includes("actualState R (columnSum r R) "+i+"="),"G cut");}
 ck("source.NG_four_cells",([...S.matchAll(/:= accepted10459Ten\[ng_cell\]/g)]).length===4,"four original scalar cells");
 ck("source.NG_nine_supplier",S.includes("accepted10459Ten[ng_zero_one_nine] _ _ _ cell3")&&S.includes("rcases branches with ⟨source3,low4⟩ | ⟨source3,low4⟩"),"both original neutral9 branches before returning");
 ck("source.G_frame",S.includes("accepted10459Escape[ten_head_growing_four_frame] 4 5 9 q R ad room one head"),"accepted special first10 growing frame");
 ck("source.G_three_emissions",([...S.matchAll(/:= accepted10459Ten\[growing_emission\]/g)]).length===3,"second, third, fourth physical output equations");
 ck("source.G_four_reverse_transitions",([...S.matchAll(/:= \(folded_carry_transition q R [0-3]/g)]).length===4,"every reflected carry retained");
 ck("source.G_zero_actual_exclusion",S.includes("_root_.Direct196Overflow.BNineFourteenZeroExclusion.actual_nine_fourteen_zero_impossible\n        t R r can bad"),"pending9140 used on same canonical r/R and its own clock");
 ck("source.G_first_residue",S.includes("q 1%10=4")&&S.includes("have second : q 1=14"),"source second14");
 ck("source.G_third_cases",S.includes("have third : q 2=0")&&S.includes("have third : q 2=9")&&S.includes("show carry q (R-2)=0 ∨ carry q (R-2)=1"),"both reflected-bit cases retained until actual exclusion");
 ck("source.G_last_modulo",S.includes("(q 3+1)%10=9")&&S.includes("fourthReverse : 1=(q 3+carry q (R-4))/10")&&S.includes("have fourth : q 3=18"),"reverse excludes spurious source8");
 ck("source.no_G_final_bit_fixed",S.includes("⟨carry q (R-4),by omega")&&gPart.includes("Int.ofNat (8+f)"),"actual final bit and delay8+f");
 ck("reuse.count",U.donors.length===15&&U.private_alias_count===8&&U.public_declared_donor_count===7,"eight private aliases and seven public APIs");
 const refs=new Set();
 for(const d of U.donors){const b=files[d.reference_path];ck("donor."+d.name+".exact",b.includes(d.declaration_body)&&utf8(d.declaration_body).length===d.declaration_bytes&&sha256(d.declaration_body)===d.declaration_sha256,"whole exact declaration retained");
  ck("donor."+d.name+".zero_credit",d.new_proof_credit===0&&d.accepted_body_copied_into_target===false&&!S.includes(d.declaration_body.trim()),"no copied accepted proof");
  if(d.kind==="private_direct_alias")ck("donor."+d.name+".alias",S.includes(d.macro+"["+d.name+"]")&&new RegExp("^private theorem "+d.name+"\\b").test(d.declaration_body),"exact private direct use");else ck("donor."+d.name+".public",new RegExp("^theorem "+d.name+"\\b").test(d.declaration_body)&&S.includes(d.name),"public direct use");
  if(!refs.has(d.module)){ck("reference."+d.module+".pin",utf8(b).length===d.source.bytes&&sha256(b)===d.source.sha256,"whole source bytes/hash");ck("reference."+d.module+".row",eq(d.source,P.providers[d.module].source),"literal qualified row");ck("reference."+d.module+".imports",eq([...b.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),P.providers[d.module].imports),"complete import list");refs.add(d.module);}
 }
 const parent="P196.Direct196Overflow.BNineFourteenZeroExclusion",pp=P.pending_providers[parent];
 ck("pending9140.exact_count",Object.keys(P.pending_providers).length===1&&P.pending_provider_count===1,"one explicitly pending supplier");
 for(const[label,path,pin]of[["source","reference/BNineFourteenZeroExclusion.lean",pp.source],["audit","reference/BNineFourteenZeroExclusion.full2.audit.lean",pp.audit],["map","reference/9140_source_packet.json",pp.source_packet]])ck("pending9140."+label,utf8(files[path]).length===pin.bytes&&sha256(files[path])===pin.sha256,"whole exact pending body");
 ck("pending9140.not_accepted",!P.providers[parent]&&pp.status==="SOURCE_ONLY_UNCOMPILED"&&U.pending_api_status==="SOURCE_ONLY_UNCOMPILED","no acceptance invented");
 ck("pending9140.public_header",files["reference/BNineFourteenZeroExclusion.lean"].includes("theorem actual_nine_fourteen_zero_impossible\n    (t n : Nat) (d : Nat → Nat)\n    (can : Canonical (orbit 196 t) d n)\n    (head : wordPrefix (columnSum d n) 3=[9,14,0]) : False"),"exact unguarded new dependency");
 for(const [macro,module,space]of[["accepted10459Ten","P196.Direct196Overflow.BTenEighteenZeroNineReturn","Direct196Overflow.BTenEighteenZeroNineReturn"],["accepted10459Escape","P196.Actual196BandP1EscapeRestriction","Actual196BandP1EscapeRestriction"]])ck(macro+".official_names",S.includes('macro "'+macro+'["')&&S.includes("let supplier := "+String.fromCharCode(96)+module)&&S.includes("let space := "+String.fromCharCode(96)+space)&&S.includes("Lean.mkPrivateNameCore supplier (space ++ n.getId)"),"exact module and namespace");
 ck("providers.count",Object.keys(P.providers).length===138&&P.accepted_provider_count===138,"138 accepted rows");
 for(const[m,r]of Object.entries(P.providers)){ck("provider."+m+".whole",eq(r,B.providers[m]),"whole original138 qualification");ck("provider."+m+".imports",eq(r.imports,P.graph[m]),"literal imports");for(const k of["source","object"])ck("provider."+m+"."+k,Number.isInteger(r[k].bytes)&&r[k].bytes>0&&/^[a-f0-9]{64}$/.test(r[k].sha256)&&/^[a-f0-9]{40}$/.test(r[k].git_blob),"retained pin only; no object access");}
 ck("graph.nodes",Object.keys(P.graph).length===140&&P.node_count===140,"138 accepted, one pending, one target");
 const seen=new Set(),active=new Set();function visit(m){if(["Lean","Std"].includes(m))return;if(seen.has(m))return;if(active.has(m))throw Error("cycle "+m);active.add(m);if(!P.graph[m])throw Error("missing "+m);P.graph[m].forEach(visit);active.delete(m);seen.add(m);}visit(P.target.module);
 ck("graph.minimal",seen.size===140,"all nodes reachable");ck("graph.order",P.topological_order.length===140&&new Set(P.topological_order).size===140&&P.topological_order.every(m=>seen.has(m)&&P.graph[m].filter(d=>seen.has(d)).every(d=>P.topological_order.indexOf(d)<P.topological_order.indexOf(m))),"complete acyclic topological order");ck("graph.runtime",eq([...new Set(Object.values(P.graph).flat().filter(m=>!m.startsWith("P196.")))].sort(),["Lean","Std"]),"existing standard roots only");
 const solve=(new Function(files["checks/original_scalar_predecessors.js"]))(),raw=solve([10,4,5,9]),saved=J(files["evidence/original_initial_scalar_cases.json"]).find(x=>eq(x.head,[10,4,5,9]));
 ck("scalar.seven_original_cases",eq(raw,saved.predecessors)&&raw.length===7,"complete original-equation physical cases");
 const excluded=raw.filter(r=>r.mode==="G"&&r.head[2]===0),live=raw.filter(r=>!excluded.includes(r));
 ck("scalar.zero_cases_only",excluded.length===3&&excluded.every(r=>eq(r.head.slice(0,3),[9,14,0])),"exact pending9140 scope");
 const expected=[{mode:"NG",head:[5,2,2,9],low:[0,0,0,0],far:[0,0,1,1]},{mode:"NG",head:[5,2,2,14],low:[0,0,0,1],far:[0,0,1,1]},{mode:"G",head:[9,14,9,18],low:[0,1,1,1],far:[1,1,1,0]},{mode:"G",head:[9,14,9,18],low:[0,1,1,1],far:[1,1,1,1]}];
 ck("scalar.four_retained_cases",eq(live,expected),"both NG heads and both final growing far bits");
 for(const r of live){const delays=r.mode==="G"?r.head.map((v,i)=>(v+r.far[i])%10):[-1,-1,-1,-1];ck("scalar.delay."+r.mode+"."+r.head.join("_")+"."+r.far[3],r.mode==="NG"?eq(delays,[-1,-1,-1,-1]):eq(delays,[0,5,0,8+r.far[3]]),{delays});}
 ck("width5.reflection",4!==9,"current positions1 and3 differ");
 ck("width6.reflection",5!==9,"current positions2 and3 differ");
 ck("width7.center",9%2===1,"current position3 is odd");
 const old=files["history/width7_draft.lean"],oldD=/^def TenFourFiveNineEarlierAt .*? :=\n([\s\S]*?)\n\ntheorem/m.exec(old)[1];
 ck("history.private_prefix_literal",S.slice(0,S.indexOf("\ndef "))===old.slice(0,old.indexOf("\ndef ")),"all raw/private supplier applications unchanged by width strengthening");
 ck("history.predicate_delta",oldD.replace("7≤n ∧ 4≤t","8≤n ∧ 4≤t")===D.body,"only top current width changed in predicate");
 ck("history.theorem_header_literal",old.includes(C.header+" := by"),"entry type unchanged");
 ck("scope.no_whole_False",C.raw_type.endsWith("TenFourFiveNineEarlierAt t n d")&&S.includes("No complete10459 exclusion is asserted"),"honest necessary-history endpoint");
 return {schema:"p196.direct196.10459-return.author-checks.v1",status:"PASS_AUTHOR_SOURCE_CHECKS_PENDING_9140_PEER_AND_NATIVE",author:true,independent_peer:false,passed:checks.length,failed:0,checks,original_scalar_cases:raw,retained_after_pending9140:live,native_actions:0,accepted_proof_replays:0,object_reads:0,restorations:0,original_transition_queries:0};
};
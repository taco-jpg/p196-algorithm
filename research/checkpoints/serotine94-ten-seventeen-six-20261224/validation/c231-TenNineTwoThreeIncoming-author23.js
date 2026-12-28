function validate(I,U) {
 const checks=[];const add=(name,pass,evidence)=>{checks.push({name,pass:!!pass,evidence});if(!pass)throw Error(name);};
 const eq=(a,b)=>U.canonical(a)===U.canonical(b),pin=(s,p)=>U.git(s)===p.blob&&U.bytes(s)===p.bytes&&U.sha256(s)===p.sha256;
 const C=I.conservation,S=I.source,A=I.audit;
 add("complete-source-pin",pin(S,C.source),C.source);
 add("complete-audit-pin",pin(A,C.audit),C.audit);
 add("four-part-source-forward",C.source_parts.map(x=>x.complete).join("")===S,4);
 add("source-part-identities",C.source_parts.every(x=>U.bytes(x.complete)===x.bytes&&U.sha256(x.complete)===x.sha256),4);
 add("whole-two-donor-identities",C.whole_donors.length===2&&C.whole_donors.every(x=>pin(x.complete_text,x.pin)),2);
 add("five-literal-private-copies",C.literal_private_copies.length===5&&C.literal_private_copies.every(x=>{const d=C.whole_donors.find(y=>y.pin.blob===x.source.blob);return d&&d.complete_text.slice(x.source_code_unit_start,x.source_code_unit_start+x.complete_text.length)===x.complete_text&&U.bytes(x.complete_text)===x.bytes&&U.sha256(x.complete_text)===x.sha256;}),5);
 const n=C.source_normalization;
 add("whole-normalization-forward-and-inverse",pin(n.complete_baseline,n.baseline)&&n.complete_baseline.split(n.from).length===2&&n.complete_baseline.replace(n.from,n.to)===S&&S.split(n.to).length===2&&S.replace(n.to,n.from)===n.complete_baseline,"explicit numeric predecessor index");
 add("full9-interface",I.interfaces.length===1&&I.interfaces[0].explicit_inputs===9&&I.interfaces[0].name==="Direct196Nongrowth.TenNineTwoThreeIncoming.physical_ten_nine_two_three_incoming",9);
 add("complete-audit-parser-record",eq(I.interfaces,C.complete_public_interface)&&A.includes("#print axioms "+I.interfaces[0].name),"full type and qualified audit");
 add("no-holes-or-custom-axioms",!/\b(sorry|admit|axiom|native_decide)\b/.test(S+"\n"+A),"source and audit");
 add("strict-options",S.includes("set_option autoImplicit false")&&S.includes("set_option Elab.async false")&&A.includes("set_option autoImplicit false")&&A.includes("set_option Elab.async false"),"literal");
 add("both-modes-whole-data",S.includes("NongrowingThreeData p L N 5 4 11 0 0 1 0 1 B ∨")&&S.includes("GrowingNineNineTwelveBitData p L N B")&&S.includes("Prefix p L 9 9 (12 + B)"),"nongrowing and growing");
 add("original-assumptions-retained",S.includes("Admissible L p ∧ PhysicalStep p target L N ∧ B ≤ 1 ∧")&&S.includes("refine ⟨ha, edge, bit, prefixData, ?_⟩"),"same source and edge");
 add("source-width-derived",S.includes("input_width_ge_four p L 10 9 (2 + B) ha emitted (by omega) (by omega)"),"no caller width");
 add("last-reflected-carry-free",S.includes("FirstThreeCarryPorts p L 0 0 1 1 1 (carry p (L - 3))")&&S.includes("carry p (L - 3) ≤ 1"),"bounded, not fixed");
 const ctx=C.complete_source_context,g=C.literal_import_graph;
 add("five-context-node-identities",ctx.length===5&&ctx.every(x=>pin(x.complete_text,x.pin))&&eq(ctx.map(x=>x.module),g.nodes),5);
 const edges=ctx.flatMap(x=>[...x.complete_text.matchAll(/^import ([A-Za-z0-9_.]+)$/gm)].map(m=>m[1]).filter(y=>y!=="Std").map(y=>({from:x.module,to:y})));
 add("literal-five-project-edges",edges.length===5&&eq(edges,g.edges),5);
 add("topological-imports",edges.every(x=>g.nodes.indexOf(x.to)>=0&&g.nodes.indexOf(x.to)<g.nodes.indexOf(x.from)),"complete closure");
 add("three-original-descriptors-preserved",eq(C.original_dependencies,I.original_dependencies)&&eq(C.exact_original_bindings,I.original_bindings)&&C.original_dependencies.length===3,3);
 const rows=[];
 for(const B of [0,1])for(const G of [0,1])for(let X=1;X<=18;X++)for(let Y=0;Y<=18;Y++)for(let Z=0;Z<=18;Z++)for(const H1 of [0,1])for(const H2 of [0,1])for(const H3 of [0,1]){
  const K1=Math.floor(X/10),K2=Math.floor((Y+K1)/10),K3=Math.floor((Z+K2)/10);
  if(Math.floor((X+H1)/10)!==G||Math.floor((Y+H2)/10)!==H1||Math.floor((Z+H3)/10)!==H2)continue;
  const R=[10,9,2+B],ok=G===0?R[0]+10*(K1+G)===2*X+H1&&R[1]+10*(K2+H1)===2*Y+K1+H2&&R[2]+10*(K3+H2)===2*Z+K2+H3:R[0]+10*K1===X+1&&R[1]+10*(K2+G)===Y+X+K1+H1&&R[2]+10*(K3+H1)===Z+Y+K2+H2;
  if(ok)rows.push({B,G,source:[X,Y,Z],low:[K1,K2,K3],high:[H1,H2,H3],target:R});
 }
 add("exact-six-local-rows",rows.length===6&&eq(rows,I.local_rows),"bounded local equations only");
 add("nongrowing-family",rows.filter(x=>x.G===0).every(x=>eq(x.source,[5,4,11])&&eq(x.low,[0,0,1])&&eq(x.high,[0,1,x.B])),"two rows");
 add("growing-family",rows.filter(x=>x.G===1).every(x=>eq(x.source,[9,9,12+x.B])&&eq(x.low,[0,0,1])&&x.high[0]===1&&x.high[1]===1),"four rows; high3 free");
 add("no-native-or-occurrence-claim",C.scope.native_acceptance===false&&C.scope.global_occurrence===false&&C.scope.ref_action===false,"source construction only");
 return {status:"AUTHOR_SOURCE_CHECKS_ONLY",checks,check_count:checks.length,all_checks_pass:true,local_rows:rows,native:"NOT_RUN"};
}
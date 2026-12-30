function reviewPhase36Partition(docs,own,called,H) {
  const checks=[], eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b), clean=s=>s.replace(/\s/g,"");
  const check=(id,pass,evidence={})=>checks.push({id,pass:!!pass,evidence});
  const sourceByPin=new Map(Object.values(docs).map(d=>[d.pin.git_blob,d]));
  const all=own.concat(called), qn=new Map(all.map(r=>[r.qualified_name,r]));
  const o=n=>own.find(r=>r.name===n), c=n=>{const r=called.find(r=>r.qualified_name===n);if(!r)throw Error("Missing called "+n);return r;};
  const literal=r=>{if(!/^[\[\]0-9,\s]+$/.test(r.body))throw Error("Nonliteral list "+r.name);return JSON.parse(r.body);};
  const key=q=>q.reduce((a,x)=>19n*a+BigInt(x),0n), rowKey=q=>JSON.stringify(q), set=qs=>new Set(qs.map(rowKey));
  function treeParse(text) {
    let i=0;
    const ws=()=>{while(i<text.length&&/\s/.test(text[i]))i++;};
    function take(t){ws();if(text.slice(i,i+t.length)!==t)throw Error("Tree token "+i+" "+t);i+=t.length;}
    function rec(){
      ws();if(text.startsWith(".empty",i)){i+=6;return {rows:[],left:null,right:null,value:null};}
      take("(");take(".node");const l=rec();ws();const start=i;take("[");
      while(i<text.length&&text[i]!=="]"){if(!/[0-9,\s]/.test(text[i]))throw Error("Non-Nat tree literal");i++;}
      take("]");const value=JSON.parse(text.slice(start,i)),r=rec();take(")");
      return {rows:l.rows.concat([value],r.rows),left:l,right:r,value};
    }
    const t=rec();ws();if(i!==text.length)throw Error("Tree suffix");return t;
  }
  function containsLiteral(q,t){while(t.value){if(eq(q,t.value))return true;t=key(q)<key(t.value)?t.left:t.right;}return false;}
  for(const d of Object.values(docs))check("whole_source_or_data_identity:"+d.path,eq(H.pin(d.text),d.pin),{source:d.pin});
  for(const r of all){
    const d=sourceByPin.get(r.source.git_blob);
    check("full_type_body:"+r.qualified_name,r.type+r.separator+r.body===r.full);
    check("declaration_pin:"+r.qualified_name,eq(H.pin(r.full),r.full_pin));
    check("type_pin:"+r.qualified_name,eq(H.pin(r.type),r.type_pin));
    check("body_pin:"+r.qualified_name,eq(H.pin(r.body),r.body_pin));
    check("whole_source_interval:"+r.qualified_name,!!d&&eq(H.utf8(d.text).slice(r.span.start_byte,r.span.end_byte),H.utf8(r.full)),{source:r.source,span:r.span});
  }
  check("own_18_declarations_15_theorems",own.length===18&&own.filter(r=>r.kind==="theorem").length===15);
  const root="W20ScalarT240.Terminal22Selected16Forced24HeadsThrough36.";
  const tree36=treeParse(c(root+"tree36").body.trim()).rows;
  check("terminal_forest_alias",clean(c(root+"forest36").body)===".leaftree36");
  check("terminal_at_alias",clean(c(root+"at36").body)==="forestMembersforest36");
  const originals=JSON.parse(docs["reference/TwelveHeadOriginalResult.json"].text), nodes=originals.nodes.filter(n=>n.phase===36);
  const C=JSON.parse(docs["reference/CLASSIFICATION.json"].text);
  const sorted=xs=>xs.slice().sort((a,b)=>key(a)<key(b)?-1:key(a)>key(b)?1:0);
  check("terminal_tree_exact_saved_rows",eq(tree36,sorted(nodes.map(n=>n.prefix))),{count:tree36.length});
  check("classification_original_result_identity",eq(C.original_result,docs["reference/TwelveHeadOriginalResult.json"].pin));
  check("classification_records_count",C.classifications.length===288&&nodes.length===288);
  const groups={earlierMatched36:literal(o("earlierMatched36")),oldMatched36:literal(o("oldMatched36")),remaining36:literal(o("remaining36"))};
  for(const [name,rows]of Object.entries(groups)){
    check("partition_literal_exact_input:"+name,eq(rows,C[name]),{count:rows.length});
    check("partition_literal_unique:"+name,set(rows).size===rows.length);
    check("partition_literal_numeric_order:"+name,eq(rows,sorted(rows)));
  }
  const expectedCounts={earlierMatched36:19,oldMatched36:45,remaining36:224};
  for(const [name,count]of Object.entries(expectedCounts))check("partition_count:"+name,groups[name].length===count);
  const groupSets=Object.fromEntries(Object.entries(groups).map(([n,rs])=>[n,set(rs)]));
  const union=Object.values(groups).flat(), terminalSet=set(tree36);
  check("partition_union_exact",set(union).size===288&&union.length===288&&union.every(q=>terminalSet.has(rowKey(q))));
  const leafSpecs=[
    ["next","W20ScalarT240.Terminal22TenOneEightEighteenNextColumn.pTree36",361],
    ["persistent","W20ScalarT240.Terminal22PersistentColumnFiveCut.nTree36",614],
    ["column","W20ScalarT240.Terminal22TenOneFiveEighteenColumn.rTree36",26],
    ["two","W20ScalarT240.Terminal22PersistentTwoColumnFourCut.aTree36",475],
    ["three","W20ScalarT240.Terminal22PersistentThreeColumnFourCut.aTree36",38],
    ["earlier","W20ScalarT240.Terminal22Preimage171Earlier.aTree36",118]
  ];
  const leafTrees={},leafSets={};
  for(const [name,qn,count]of leafSpecs){
    const r=c(qn),t=treeParse(r.body.trim());leafTrees[name]=t;leafSets[name]=set(t.rows);
    const metadata=C.earlier_forest.leaves.find(x=>x.name===name);
    check("leaf_exact_source:"+name,!!metadata&&eq(r.source,metadata.source)&&metadata.declaration===r.name);
    check("leaf_exact_count:"+name,t.rows.length===count&&metadata.rows===count);
    check("leaf_unique_order:"+name,leafSets[name].size===count&&eq(t.rows,sorted(t.rows)));
    for(let j=0;j<t.rows.length;j++)check("leaf_Nat10_literal:"+name+":"+j,t.rows[j].length===10&&t.rows[j].every(x=>Number.isSafeInteger(x)&&0<=x&&x<=18));
  }
  const chains=[
    ["W20ScalarT240.Terminal22TenOneFiveEighteenColumn.fTree36",".join (.join (.leaf Terminal22TenOneEightEighteenNextColumn.pTree36) (.leaf Terminal22PersistentColumnFiveCut.nTree36)) (.leaf rTree36)"],
    ["W20ScalarT240.Terminal22PersistentTwoColumnFourCut.priorTree36","Terminal22TenOneFiveEighteenColumn.fTree36"],
    ["W20ScalarT240.Terminal22PersistentTwoColumnFourCut.oneTree36",".join priorTree36 (.leaf aTree36)"],
    ["W20ScalarT240.Terminal22PersistentThreeColumnFourCut.oneTree36",".join Terminal22PersistentTwoColumnFourCut.oneTree36 (.leaf aTree36)"],
    ["W20ScalarT240.Terminal22Preimage171Earlier.oneTree36",".join Terminal22PersistentThreeColumnFourCut.oneTree36 (.leaf aTree36)"]
  ];
  for(const [n,body]of chains)check("six_leaf_forest_chain:"+n,clean(c(n).body)===clean(body));
  const old55=literal(c("W20ScalarT240.Terminal22Selected16FreshResidual27Through36.rows36")),oldSet=set(old55);
  const residual22=literal(c("W20ScalarT240.Terminal22Selected16ResidualThrough45.pAt36")),residualSet=set(residual22);
  check("old_provider_cardinalities",old55.length===55&&oldSet.size===55&&residual22.length===22);
  const byId=new Map(nodes.map(n=>[n.id,n]));
  const seen=new Set();
  for(const r of C.classifications){
    const n=byId.get(r.id),k=rowKey(r.prefix);seen.add(r.id);
    check("saved_terminal_identity:"+r.id,!!n&&eq(n.prefix,r.prefix)&&eq(n.context_ids,r.context_ids)&&r.phase===36,{id:r.id});
    const leaves=leafSpecs.map(x=>x[0]).filter(name=>leafSets[name].has(k));
    check("saved_leaf_labels:"+r.id,eq(leaves,r.earlier_leaves),{leaves});
    check("saved_old55_label:"+r.id,r.old55===oldSet.has(k));
    check("saved_old22_label:"+r.id,r.residual===residualSet.has(k));
    const categories=[groupSets.earlierMatched36.has(k),groupSets.oldMatched36.has(k),groupSets.remaining36.has(k)];
    check("disjoint_exhaustive_category:"+r.id,categories.filter(Boolean).length===1);
    check("category_matches_existing_providers:"+r.id,eq(categories,[leaves.length>0,oldSet.has(k),leaves.length===0&&!oldSet.has(k)]));
  }
  check("all_terminal_ids_retained_once",seen.size===288);
  for(const q of groups.earlierMatched36)check("actual_contains19:"+rowKey(q),leafSpecs.some(([n])=>containsLiteral(q,leafTrees[n])));
  for(const q of groups.oldMatched36)check("old55_mem45:"+rowKey(q),oldSet.has(rowKey(q)));
  check("no_old22_additional_provider",nodes.every(n=>!residualSet.has(rowKey(n.prefix))));
  const ea="W20ScalarT240.Terminal22Selected16EarlierAnyPhaseExclusion.";
  const names=s=>[...s.matchAll(/\b(?:one|two)Tree\d+\b/g)].map(m=>m[0]);
  check("earlier_j14_one_tree36",names(c(ea+"oneSequence").body)[14]==="oneTree36");
  check("earlier_j14_two_tree36",names(c(ea+"twoSequence").body)[14]==="twoTree36");
  check("earlier_depth_definition",clean(c(ea+"fullDepth").body)==="15-(j+1)/4");
  check("earlier_j14_phase_and_depth",22+14===36&&15-Math.floor((14+1)/4)===12&&12-2===10&&12-1===11&&14<=31);
  const seed=literal(c(root+"seedRows")),heads=literal(c("W20ScalarT240.Terminal22Selected16Forced24Code0Reduced.remainingHeads25"));
  check("definitional_seed_head_identity",eq(seed,heads)&&seed.length===12);
  const params=r=>clean(r.type.slice(r.type.indexOf("(width"),r.type.lastIndexOf(") :")+1));
  check("code0_same_all_antecedents",params(o("caps_forced24_code0_remaining36"))===params(c("W20ScalarT240.Terminal22Selected16Forced24Code0Reduced.caps_forced24_code0_remaining_heads")));
  check("code3_same_all_antecedents",params(o("caps_code3_remaining36"))===params(c("W20ScalarT240.Terminal22Selected16Forced24Code0Reduced.caps_code3_remaining_heads")));
  check("code0_retains_packed_Fin8",o("caps_forced24_code0_remaining36").type.includes("(code : Fin 8)")&&clean(o("caps_forced24_code0_remaining36").type).includes("(hremaining:code.val/4=0)"));
  check("code3_retains_exact_code3",o("caps_code3_remaining36").type.includes("(code : Fin 8)")&&clean(o("caps_code3_remaining36").type).includes("(hthree:code.val=3)"));
  const common=["(width:Nat)","(rows:List(ListNat))","(hc:capsBwidthrows=true)","(b:Nat)","(hb:b=0∨b=80∨b=160)","(hw15:15≤width)","(h27:(rows.getD(b+27)[]).take7=[14,13,6,4,6,5,2])","(h36:(rows.getD(b+36)[]).getD40=13)"];
  for(const r of own.filter(r=>r.name.startsWith("caps_"))){
    for(const s of common)check("same_actual_parameter:"+r.name+":"+s,clean(r.type).includes(s));
    check("no_extra_provider_or_witness_premise:"+r.name,!/CaseFacts|ProviderCertificate|HasContinuation/.test(r.type));
  }
  check("earlier_actual_specialization_call",clean(o("caps_earlier_entry36_excluded").body).includes("widthrowshcbhbhw15h27h3614(bydecide)")&&clean(o("caps_earlier_entry36_excluded").body).includes("exactOr.inlhentry"));
  check("old55_same_row_two_calls",clean(o("caps_old55_entry36_excluded").body).includes("caps_rows36_unmatchedwidthrowshcbhbhw15h27h36hentry")&&clean(o("caps_old55_entry36_excluded").body).includes("caps_unmatched36_excludedwidthrowshcbhbhw15h27h36hu"));
  check("retained_twelve_head_actual_call",clean(o("caps_twelve_heads_remaining36").body).includes("caps_endpoint36widthrowshcbhbhw15h27h36hentry"));
  const ownTexts=Object.values(docs).filter(d=>d.path.startsWith("source/"));
  check("no_unproved_axiom_or_native_decider",ownTexts.every(d=>!/^\s*(?:axiom|sorry|admit)\b|native_decide/m.test(d.text)));
  const prints=ownTexts.flatMap(d=>[...d.text.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]));
  check("all_15_theorem_prints_exact",eq(prints,own.filter(r=>r.kind==="theorem").map(r=>r.name)));
  const available=new Set(["P196.W20ScalarT240.Terminal22Selected16Forced24HeadsPhase36Partition","P196.W20ScalarT240.Terminal22Selected16Forced24HeadsThrough36Data","P196.W20ScalarT240.Terminal22Preimage171EarlierTree36","P196.W20ScalarT240.Terminal22Selected16FreshResidual27Through36Literals","P196.W20ScalarT240.Terminal22Selected16Forced24HeadsThrough36Actual","P196.W20ScalarT240.Terminal22Selected16EarlierAnyPhaseExclusion","P196.W20ScalarT240.Terminal22Selected16FreshHead25Excluded","P196.W20ScalarT240.Terminal22Selected16Forced24Code0Reduced"]);
  for(const d of ownTexts)for(const m of d.text.matchAll(/^import (\S+)$/gm))check("physical_import_available:"+d.path+":"+m[1],available.has(m[1]));
  return {schema:"p196-phase36-partition-independent-static-comparison-v1",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),counts:{new_sources:2,own_declarations:own.length,theorems:15,called_records:called.length,whole_texts:Object.keys(docs).length,terminal_rows:288,earlier:19,old55:45,remaining:224,earlier_leaf_rows:leafSpecs.reduce((a,x)=>a+x[2],0)},scope:"Exact saved literals, whole source/API and actual theorem composition only. No physical/guard/query/native evaluation."};
}

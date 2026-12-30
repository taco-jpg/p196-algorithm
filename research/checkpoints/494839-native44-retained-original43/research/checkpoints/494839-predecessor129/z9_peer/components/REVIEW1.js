function compareZ9SavedData(H,files,data,dataPin){
 const checks=[],trees=[],parts=[],stages=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const ck=(id,pass)=>checks.push({id,pass:!!pass}),literal=s=>JSON.parse(s);
 function treeRows(expr){
  const re=/\.empty|\.node|\(|\)|\[[0-9,\s]*\]/g,tokens=expr.match(re)||[];
  if(expr.replace(re,"").trim())throw Error("unexpected tree token");
  let k=0;
  function read(){if(tokens[k]===".empty"){k++;return[];}if(tokens[k++]!=="("||tokens[k++]!==".node")throw Error("node");const l=read(),a=tokens[k++];if(!a?.startsWith("["))throw Error("node value");const q=literal(a),r=read();if(tokens[k++]!==")")throw Error("node close");return[...l,q,...r];}
  const rows=read();if(k!==tokens.length)throw Error("tree trailing");return rows;
 }
 function listDef(source,name){const m=source.match(new RegExp("^def "+name+" : List(?: \\(List Nat\\)| Nat) := (\\[[^\\n]*\\])$","m"));if(!m)throw Error("missing list "+name);return literal(m[1]);}
 const support=files["P196.W20ScalarT240.Terminal20TwelveTwelfthNineSupport"];
 ck("core21_exact",eq(data.core21,[9,5,13,6,8,7,9,13,12,5,9])&&eq(listDef(support,"core21"),data.core21));
 ck("goodShort_exact",eq(data.good_short,[11,13,15,17])&&eq(listDef(support,"goodShort"),data.good_short));
 ck("sourceChoices_exact",eq(data.source_choices,[1,3,5,7])&&eq(listDef(support,"sourceChoices"),data.source_choices));
 ck("source20_exact",support.includes("def source20 (v : Nat) : List Nat := [12,15,9,3,3,14,2,16,15,15,9,9,v]\n"));
 ck("source20Long_exact",support.includes("def source20Long (v w : Nat) : List Nat := source20 v ++ [w]\n"));
 const shortSeeds=Array.from({length:19},(_,w)=>w).filter(w=>!data.good_short.includes(w)).map(w=>[...data.core21,w]);
 ck("all15_bad_short_seeds",shortSeeds.length===15&&eq(data.first_cover.stages[0].states,shortSeeds));
 ck("all44_long_seeds",data.long_seeds.length===44&&eq(listDef(support,"longSeeds"),data.long_seeds)&&eq(data.second_cover.stages[0].states,data.long_seeds));
 let totalParts=0,totalSourceRows=0,totalEdges=0;
 for(const [key,label,end,prefix,initial]of[["first_cover","Short",36,"s",12],["second_cover","Long",53,"l",13]]){
  const ds=data[key].stages,base="P196.W20ScalarT240.Terminal21TwelfthNine"+label,ls=files[base+"Levels"],guard=label.toLowerCase()+"Guard",parsed=[...ls.matchAll(new RegExp("^def ("+prefix+"Tree(\\d+)) : PrefixTree := ([^\\n]+)$","gm"))];
  ck(label+":phase_count",ds.length===end-20&&parsed.length===ds.length);
  let coverRows=0,coverEdges=0;
  for(let i=0;i<ds.length;i++){
   const st=ds[i],m=parsed[i],rows=treeRows(m[3]),p=st.phase,source=ds[i-1]?.states;
   ck(label+":phase:"+p,p===21+i&&Number(m[2])===p);
   ck(label+":complete_tree:"+p,eq(rows,st.states));
   ck(label+":members_alias:"+p,ls.includes("def "+prefix+"At"+p+" : List (List Nat) := members "+prefix+"Tree"+p+"\n"));
   ck(label+":literal_rows:"+p,rows.every(q=>q.every(x=>Number.isInteger(x)&&x>=0&&x<=18))&&new Set(rows.map(JSON.stringify)).size===rows.length);
   ck(label+":same_crop:"+p,rows.every(q=>q.length===initial-Math.floor((p-21)/4)));
   ck(label+":saved_edge_references:"+p,st.edges.every(e=>Array.isArray(e)&&e.length===3&&e.every(Number.isInteger)&&e[0]>=0&&e[0]<(source?.length||0)&&(e[1]===0||e[1]===1)&&e[2]>=0&&e[2]<rows.length)&&new Set(st.edges.map(e=>e[0]+":"+e[1])).size===st.edges.length);
   if(i){const co=data[key].counts[i-1];ck(label+":saved_counts:"+p,co.phase===p&&co.states===rows.length&&co.edges===st.edges.length&&co.rejected+co.edges===2*source.length);ck(label+":saved_targets_covered:"+p,new Set(st.edges.map(e=>e[2])).size===rows.length);}
   else ck(label+":seed_edges_empty",st.edges.length===0);
   trees.push({cover:label.toLowerCase(),phase:p,rows,tree_expression:H.pin(m[3]),members_definition:prefix+"At"+p});
   stages.push({cover:label.toLowerCase(),phase:p,rows:rows.length,edges:st.edges.length,complete_saved_edges:st.edges});
   totalEdges+=st.edges.length;coverEdges+=st.edges.length;coverRows+=rows.length;
   if(p===end)continue;
   totalSourceRows+=rows.length;
   const module=base+"Step"+p,s=files[module],ps=[...s.matchAll(/^private def (part\d{3}) : List \(List Nat\) := (\[[^\n]*\])$/gm)].map((x,z)=>({name:x[1],start:z*8,count:literal(x[2]).length,rows:literal(x[2])}));
   ck(label+":part_count:"+p,ps.length===Math.ceil(rows.length/8)&&ps.length>0);
   ck(label+":complete_partition:"+p,eq(ps.flatMap(x=>x.rows),rows));
   for(let z=0;z<ps.length;z++){
    const part=ps[z],name="part"+String(z).padStart(3,"0");
    ck(label+":part_literal:"+p+":"+z,part.name===name&&part.count>0&&part.count<=8&&eq(part.rows,rows.slice(z*8,z*8+8)));
    const proof="private theorem "+name+"_step :\n    treeStepClaim "+p+" "+name+" "+prefix+"Tree"+(p+1)+" ("+guard+" "+(p+1)+") := by\n  unfold treeStepClaim\n  decide +kernel\n";
    ck(label+":closed_obligation:"+p+":"+z,s.includes(proof));
   }
   const step=label.toLowerCase()+"Step"+p,partNames=ps.map(x=>x.name),join=partNames.slice(0,-1).reduceRight((tail,n)=>n+" ++ ("+tail+")",partNames.at(-1)),conj=partNames.slice(0,-1).reduceRight((tail,n)=>"⟨"+n+"_step c, "+tail+"⟩",partNames.at(-1)+"_step c");
   const body=ps.length===1?"  exact "+partNames[0]+"_step\n":"  have partition : "+prefix+"At"+p+" = "+join+" := by rfl\n  rw [partition]\n  intro c\n  simp only [List.all_append, Bool.and_eq_true]\n  exact "+conj+"\n";
   ck(label+":whole_step_reassembly:"+p,s.includes("theorem "+step+" : treeStepClaim "+p+" "+prefix+"At"+p+" "+prefix+"Tree"+(p+1)+" ("+guard+" "+(p+1)+") := by\n"+body+"\n#print axioms "+step+"\n"));
   const aggregate=files[base+"To"+end+"Support"];
   ck(label+":aggregate_alias:"+p,aggregate.includes("theorem "+step+" : treeStepClaim "+p+" "+prefix+"At"+p+" "+prefix+"Tree"+(p+1)+" ("+guard+" "+(p+1)+") :=\n  Terminal21TwelfthNine"+label+"Step"+p+"."+step+"\n"));
   parts.push({cover:label.toLowerCase(),phase:p,source_module:module,parts:ps,source_count:rows.length});totalParts+=ps.length;
  }
  const count=data.counts[label==="Short"?0:1];
  ck(label+":summary_counts",count.rows===coverRows&&count.edges===coverEdges&&count.last_phase===end&&count.final_rows===0&&count.seeds===ds[0].states.length);
  ck(label+":empty_terminal",ds.at(-1).states.length===0&&ls.includes("def "+prefix+"Tree"+end+" : PrefixTree := .empty\n"));
 }
 ck("49trees47steps",trees.length===49&&parts.length===47);
 ck("12603source_rows",totalSourceRows===12603);
 ck("20095saved_edges",totalEdges===20095);
 const short=data.short_scalar_cases,long=data.long_scalar_cases,shortKeys=new Set(short.map(x=>x.v+":"+x.c)),longKeys=new Set(long.map(x=>x.v+":"+x.w+":"+x.c));
 ck("38_complete_short_input_records",short.length===38&&shortKeys.size===38&&short.every(x=>Number.isInteger(x.v)&&x.v>=0&&x.v<19&&(x.c===0||x.c===1)));
 ck("short_record_target_shape",short.every(x=>x.target.length===12&&x.target.every(n=>Number.isInteger(n)&&n>=0&&n<=18)));
 ck("short_zero_carry_core",short.filter(x=>x.reverse_carry_at12===0).every(x=>eq(x.target.slice(0,11),data.core21)));
 const admissible=short.filter(x=>x.reverse_carry_at12===0&&data.good_short.includes(x.target[11]));
 ck("saved_short_inverse_projection",eq([...new Set(admissible.map(x=>x.v))].sort((a,b)=>a-b),data.source_choices));
 ck("152_complete_long_input_records",long.length===152&&longKeys.size===152&&long.every(x=>data.source_choices.includes(x.v)&&Number.isInteger(x.w)&&x.w>=0&&x.w<19&&(x.c===0||x.c===1)));
 ck("long_record_target_shape",long.every(x=>x.target.length===13&&eq(x.target.slice(0,11),data.core21)&&x.target.every(n=>Number.isInteger(n)&&n>=0&&n<=18)));
 const targetSet=new Set(long.map(x=>JSON.stringify(x.target))),seedSet=new Set(data.long_seeds.map(JSON.stringify));
 ck("complete44_saved_long_images",targetSet.size===44&&seedSet.size===44&&[...targetSet].every(x=>seedSet.has(x)));
 ck("short_seed_theorem",files["P196.W20ScalarT240.Terminal21TwelfthNineShortLevels"].includes("theorem seedShort : ∀ w : Fin 19, w.val∉goodShort →\n    contains (core21 ++ [w.val]) sTree21=true := by\n  decide +kernel\n"));
 ck("long_seed_theorem",files["P196.W20ScalarT240.Terminal21TwelfthNineLongLevels"].includes("theorem seedLong : longSeeds.all (fun q => contains q lTree21)=true := by\n  decide +kernel\n"));
 ck("short_inverse_statement",support.includes("theorem shortInverse : ∀ v : Fin 19, ∀ c : Fin 2,\n    (v.val+c.val)/10 = 0 →\n    ((partialRaw 20 (source20 v.val) c.val).drop (advance 20)).getD 11 0 ∈ goodShort →\n      v.val ∈ sourceChoices := by\n  decide +kernel\n"));
 ck("tail_exclusion_statement",support.includes("theorem sourceChoices_exclude_tail :\n    14 ∉ sourceChoices ∧ 2 ∉ sourceChoices ∧ 8 ∉ sourceChoices := by\n  decide +kernel\n"));
 ck("long_image_statement",support.includes("theorem longImage : ∀ v w : Fin 19, ∀ c : Fin 2,\n    v.val ∈ sourceChoices →\n    (partialRaw 20 (source20Long v.val w.val) c.val).drop (advance 20) ∈ longSeeds := by\n  decide +kernel\n"));
 return{schema:"p196-z9-independent-retained-data-tree-partition-comparison-v1",status:checks.every(x=>x.pass)?"PASS_RETAINED_LITERALS":"FAIL",checks,data_source:dataPin,counts:{trees:trees.length,steps:parts.length,finite_parts:totalParts,source_rows:totalSourceRows,saved_edges:totalEdges,short_scalar_records:short.length,long_scalar_records:long.length},trees,partitions:parts,stages,complete_saved_scalar_records:{short,long},qualification:"All rows, edge indices, finite input records, literal trees, source partitions, aggregate statements and recorded counts were compared. Scalar conditions were projected from saved records. No partialRaw, partialEdgeB, cyclic predicate, model, transition or census was evaluated; no Lean or native invocation."};
}

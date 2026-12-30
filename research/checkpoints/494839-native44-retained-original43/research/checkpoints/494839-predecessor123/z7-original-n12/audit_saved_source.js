function auditZ7Sources(files,data,H){
 const checks=[],trees=[],parts=[];const ok=(id,p,details)=>checks.push({id,pass:!!p,...(details===undefined?{}:{details})}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),key=q=>q.reduce((a,x)=>19n*a+BigInt(x),0n);
 const actual=files.find(f=>f.path==="Terminal20TwelveTwelfthSevenCut.lean.txt").text;
 for(const [which,label,end,k0]of[["first","Short",36,12],["second","Long",45,13]]){
  const pre=label==="Short"?"s":"l",guard=label.toLowerCase()+"Guard",stages=data[which].stages,level=files.find(f=>f.path==="Terminal21TwelfthSeven"+label+"Levels.lean.txt").text;
  const re=new RegExp("^def "+pre+"Tree(\\d+) : PrefixTree := ([^\\n]+)\\ndef "+pre+"At\\1 : List \\(List Nat\\) := members "+pre+"Tree\\1","gm"),matches=[...level.matchAll(re)];
  ok(label+"_full_tree_count",matches.length===stages.length);
  for(const m of matches){const phase=+m[1],body=m[2],tok=body.match(/\.node|\.empty|\[[0-9,\s]+\]|\(|\)/g)||[];let i=0;
   function parse(){const t=tok[i++];if(t===".empty")return{rows:[],height:0,balanced:true,ordered:true};if(t!=="("||tok[i++]!==".node")throw Error("tree syntax");const l=parse(),v=JSON.parse(tok[i++]),r=parse();if(tok[i++]!==")")throw Error("close");return{rows:[...l.rows,v,...r.rows],height:1+Math.max(l.height,r.height),balanced:l.balanced&&r.balanced&&Math.abs(l.height-r.height)<=1,ordered:l.ordered&&r.ordered&&l.rows.every(x=>key(x)<key(v))&&r.rows.every(x=>key(v)<key(x))};}
   const parsed=parse(),st=stages.find(s=>s.phase===phase),depth=k0-Math.floor((phase-21)/4);
   ok(label+"_tree_syntax_"+phase,i===tok.length&&body.replace(/\.node|\.empty|\[[0-9,\s]+\]|\(|\)|\s/g,"")==="");
   ok(label+"_tree_saved_"+phase,eq(parsed.rows,st.states));
   ok(label+"_tree_order_"+phase,parsed.balanced&&parsed.ordered&&new Set(parsed.rows.map(JSON.stringify)).size===parsed.rows.length);
   ok(label+"_tree_bounds_"+phase,parsed.rows.every(q=>q.length===depth&&q.every(x=>Number.isInteger(x)&&0<=x&&x<=18)));
   trees.push({cover:which,phase,count:parsed.rows.length,depth,source_literal:H.pin(body),exact_rows:H.pin(JSON.stringify(parsed.rows)+"\n")});
  }
  for(const st of stages.filter(s=>s.phase<end)){const s=st.phase,text=files.find(f=>f.path==="Terminal21TwelfthSeven"+label+"Step"+s+".lean.txt").text,ms=[...text.matchAll(/^private def (part\d{3}) : List \(List Nat\) := ([^\n]+)\nprivate theorem \1_step/gm)];let offset=0;
   for(const m of ms){const rows=JSON.parse(m[2]),name=m[1];ok(label+"_part_"+s+"_"+name,eq(rows,st.states.slice(offset,offset+8))&&rows.length>0&&rows.length<=8);
    ok(label+"_kernel_"+s+"_"+name,text.includes("private theorem "+name+"_step :\n    treeStepClaim "+s+" "+name+" "+pre+"Tree"+(s+1)+" ("+guard+" "+(s+1)+") := by\n  unfold treeStepClaim\n  decide +kernel"));
    parts.push({cover:which,phase:s,name,start:offset,count:rows.length,rows:H.pin(JSON.stringify(rows)+"\n")});offset+=rows.length;
   }
   ok(label+"_partition_full_"+s,offset===st.states.length&&ms.length===Math.ceil(st.states.length/8));
   ok(label+"_aggregate_full_"+s,text.includes( "theorem "+label.toLowerCase()+"Step"+s+" : treeStepClaim "+s+" "+pre+"At"+s+" "+pre+"Tree"+(s+1)+" ("+guard+" "+(s+1)+") := by"));
   ok(label+"_aggregate_glue_"+s,text.includes(" := by rfl\n  rw [partition]\n  intro c\n  simp only [List.all_append, Bool.and_eq_true]"));
   const depth=k0-Math.floor((s-21)/4),next=k0-Math.floor((s+1-21)/4);
   ok(label+"_actual_call_"+s,actual.includes("caps_tree_forward_mem width rows hc b hb "+s+" (by decide)\n      "+depth+" (by decide) hw"+depth+" "+pre+"At"+s+" "+pre+"Tree"+(s+1)+" ("+guard+" "+(s+1)+")\n      reach"+s+" guard"+(s+1)+" "+label.toLowerCase()+"Step"+s));
   ok(label+"_actual_crop_"+s,actual.includes("have reach"+(s+1)+" : (Q "+(s+1)+").take "+next+"∈"+pre+"At"+(s+1)));
  }
  ok(label+"_empty_endpoint",stages.at(-1).states.length===0&&actual.includes("simpa only ["+pre+"At"+end+", "+pre+"Tree"+end+", members, List.not_mem_nil] using reach"+end));
 }
 ok("original_width11_type",actual.includes("(hw11 : 11 ≤ width)"));
 ok("exact_original_tail13",actual.includes("different (h7.symm.trans tail)")&&actual.includes("width_successor_of_ne 12 width hw12 not12"));
 ok("exact_original_tail14",actual.includes("different (one.symm.trans tail)")&&actual.includes("different (ten.symm.trans tail)")&&actual.includes("width_successor_of_ne 13 width hw13 not13"));
 ok("distinct_actual_inward13",actual.includes("let inward13 := (norm ((Q 20).drop 13).reverse (scalarCarry (b+20))).2"));
 ok("distinct_actual_inward14",actual.includes("let inward14 := (norm ((Q 20).drop 14).reverse (scalarCarry (b+20))).2"));
 ok("exact_source_choice_witnesses",actual.includes("refine ⟨⟨0,by decide⟩,?_⟩")&&actual.includes("refine ⟨⟨1,by decide⟩,?_⟩"));
 ok("no_twelfth_or_z8_dependency",!actual.includes("TwelveTwelfthSupport")&&!actual.includes("TwelfthEight"));
 ok("official_survivor_same_original_arguments",actual.includes("Terminal20TwelvePhase45Survivor.caps_phase20_low_twelve_correlated_survivor\n    width rows hc b hb hw11 h20 hA hB hC hD h18 hN h21 h27 h36"));
 for(const f of files){const stripped=f.text.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"").replace(/#print axioms[^\n]*/g,"");ok("source_pin:"+f.path,eq(H.pin(f.text),f.pin));ok("proof_escapes_absent:"+f.path,!/\b(sorry|admit|native_decide|axiom|unsafe)\b/.test(stripped));ok("async_off:"+f.path,f.text.includes("set_option Elab.async false"));}
 return{schema:"p196-z7-full-saved-literal-partition-audit-v1",checks,trees,parts,transition_recomputations:0,census_executions:0,lean_invocations:0};
}

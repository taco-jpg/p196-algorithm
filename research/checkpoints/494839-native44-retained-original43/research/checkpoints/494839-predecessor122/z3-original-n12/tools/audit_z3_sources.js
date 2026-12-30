function auditZ3Sources(files,data,H) {
  const checks=[],treePins=[],partPins=[];
  const ok=(id,pass,details)=>checks.push({id,pass:!!pass,...(details!==undefined?{details}:{})});
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),key=q=>q.reduce((a,x)=>a*19n+BigInt(x),0n);
  const levels=files.find(x=>x.path==="Terminal20TwelfthThreeLevels.lean.txt").text;
  const matches=[...levels.matchAll(/^def tree(\d+) : PrefixTree := ([\s\S]*?)\n\ndef at\1 : List \(List Nat\) := members tree\1/gm)];
  ok("exact17_literal_trees",matches.length===17);
  for(const m of matches){const phase=+m[1],body=m[2],tok=body.match(/\.node|\.empty|\[[0-9,\s]+\]|\(|\)/g)||[];let j=0;
    function parse(){let t=tok[j++];if(t===".empty")return{rows:[],height:0,balanced:true,ordered:true};if(t!=="("||tok[j++]!==".node")throw Error("syntax");const l=parse(),v=JSON.parse(tok[j++]),r=parse();if(tok[j++]!==")")throw Error("close");return{rows:[...l.rows,v,...r.rows],height:1+Math.max(l.height,r.height),balanced:l.balanced&&r.balanced&&Math.abs(l.height-r.height)<=1,ordered:l.ordered&&r.ordered&&l.rows.every(q=>key(q)<key(v))&&r.rows.every(q=>key(v)<key(q))};}
    const t=parse(),expected=phase===36?[]:data.guarded_stages.find(s=>s.phase===phase).states,depth=phase===20?13:phase===36?9:12-Math.floor((phase-21)/4);
    ok("tree_"+phase+"_complete_syntax",j===tok.length&&body.replace(/\.node|\.empty|\[[0-9,\s]+\]|\(|\)|\s/g,"")==="");
    ok("tree_"+phase+"_exact_saved_order",eq(t.rows,expected));
    ok("tree_"+phase+"_balanced_unique_ordered",t.balanced&&t.ordered&&new Set(t.rows.map(JSON.stringify)).size===t.rows.length);
    ok("tree_"+phase+"_bounds_and_depth",t.rows.every(q=>q.length===depth&&q.every(x=>Number.isInteger(x)&&0<=x&&x<=18)));
    treePins.push({phase,count:t.rows.length,depth,height:t.height,literal:H.pin(body),ordered_rows:H.pin(JSON.stringify(t.rows)+"\n")});
  }
  for(const st of data.guarded_stages){const s=st.phase,f=files.find(x=>x.path==="Terminal20TwelfthThreeStep"+s+".lean.txt"),parts=[...f.text.matchAll(/^private def (part\d{3}) : List \(List Nat\) :=\n([\s\S]*?)\n\nprivate theorem \1_step/gm)];let offset=0;
    for(const m of parts){const rows=JSON.parse(m[2]),n=m[1],expect=st.states.slice(offset,offset+8),stmt="private theorem "+n+"_step : treeStepClaim "+s+" "+n+" tree"+(s+1)+" (targetGuard "+(s+1)+") := by\n  unfold treeStepClaim\n  decide +kernel";
      ok("partition_"+s+"_"+n,eq(rows,expect)&&rows.length>0&&rows.length<=8,{start:offset,count:rows.length});ok("kernel_body_"+s+"_"+n,f.text.includes(stmt));partPins.push({phase:s,name:n,start:offset,count:rows.length,rows:H.pin(JSON.stringify(rows)+"\n")});offset+=rows.length;
    }
    ok("partition_complete_"+s,offset===st.states.length&&parts.length===Math.ceil(st.states.length/8));
    ok("aggregate_full_type_"+s,f.text.includes("theorem step"+s+" : treeStepClaim "+s+" at"+s+" tree"+(s+1)+" (targetGuard "+(s+1)+") := by"));
    ok("aggregate_definitional_glue_"+s,f.text.includes(" := by rfl\n  rw [partition]\n  intro c\n  simp only [List.all_append, Bool.and_eq_true]"));
  }
  const actual=files.find(x=>x.path==="Terminal20TwelveTwelfthThreeCut.lean.txt").text;
  for(const st of data.guarded_stages){const s=st.phase,k=st.states[0].length,next=s===35?9:data.guarded_stages.find(x=>x.phase===s+1).states[0].length;
    ok("actual_same_row_call_"+s,actual.includes("caps_tree_forward_mem width rows hc b hb "+s+" (by decide)\n      "+k+" (by decide) hw"+k+" at"+s+" tree"+(s+1)+" (targetGuard "+(s+1)+")\n      reach"+s+" guard"+(s+1)+" step"+s));
    ok("actual_target_crop_"+s,actual.includes("have reach"+(s+1)+" : (Q "+(s+1)+").take "+next+" ∈ at"+(s+1)));
  }
  ok("actual_exact_crop_length_premise",actual.includes("(by rw [hlen s hs]; exact hk) hj"));
  ok("same_actual_thirteenth",actual.includes("let v := (Q 20).getD 12 0")&&actual.includes("bounded.1 v (by rw [prefix13]; simp)"));
  ok("same_actual_inward_bit",actual.includes("(norm ((Q 20).drop 13).reverse (scalarCarry (b+20))).2"));
  ok("original27_guard",actual.includes("rw [crop 27 11 6 (by decide) hw11 (by decide)]"));
  ok("original36_guard",actual.includes("rw [crop 36 9 4 (by decide) hw9 (by decide)]"));
  ok("empty36_actual_contradiction",actual.includes("simpa only [at36, tree36, members, List.not_mem_nil] using reach36"));
  ok("internal_width13_only",actual.includes("(hw11 : 11 ≤ width)")&&actual.includes("width_thirteen_of_twelve_ne width hw12 not12"));
  ok("original_scalar_tail_only",actual.includes("caps_scalar_tail width rows hc (b+20)")&&actual.includes("exact different (h3.symm.trans tail)"));
  for(const f of files){const stripped=f.text.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"").replace(/#print axioms[^\n]*/g,"");ok("no_proof_escape:"+f.path,!/\b(sorry|admit|native_decide|axiom|unsafe)\b/.test(stripped));ok("async_off:"+f.path,f.text.includes("set_option Elab.async false"));}
  return {schema:"p196-z3-static-literal-partition-audit-v1",checks,trees:treePins,parts:partPins,transition_recomputations:0,census_executions:0,lean_invocations:0};
}

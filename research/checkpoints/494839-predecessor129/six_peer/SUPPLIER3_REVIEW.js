function compareRootSixSuppliers(H,inputs,data,shared,api){
 const checks=[],declarations=[],ck=(id,pass)=>checks.push({id,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function parse(s,module){const ms=[...s.matchAll(/^(?:(private|protected)\s+)?(theorem|def)\s+([A-Za-z0-9_'.]+)/gm)];return ms.map((m,i)=>{let e=ms[i+1]?.index??s.length;for(const mark of["\n#print axioms","\nend "]){const j=s.indexOf(mark,m.index);if(j>=0&&j<e)e=j;}const full=s.slice(m.index,e).trimEnd()+"\n";let k=full.indexOf(" := by");if(k<0)k=full.indexOf(" :=");if(k>=0)k++;const t=k<0?full:full.slice(0,k),b=k<0?"":full.slice(k);return{module,name:m[3],kind:m[2],visibility:m[1]||"public",full_type:t,full_body:b,complete:H.pin(full),type:H.pin(t),body:H.pin(b)};});}
 const S=inputs.support.text,B=inputs.boundary.text,U=inputs.shared.text;
 for(const[key,r]of Object.entries(inputs)){ck("pin:"+key,eq(H.pin(r.text),r.pin));const ds=parse(r.text,r.module);declarations.push(...ds);const clean=r.text.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");ck("no_escape:"+key,!/\b(?:sorry|admit|axiom|native_decide|implemented_by|unsafe)\b/.test(clean));ck("options:"+key,clean.includes("set_option autoImplicit false")&&clean.includes("set_option Elab.async false"));for(const m of r.text.matchAll(/^#print axioms (\w+)$/gm))ck("print:"+key+":"+m[1],ds.some(x=>x.name===m[1]&&x.kind==="theorem"&&x.visibility==="public"));}
 function list(s,n){const m=s.match(new RegExp("^def "+n+" : List(?: \\(List Nat\\)| Nat) := (\\[[^\\n]*\\])$","m"));if(!m)throw Error("list "+n);return JSON.parse(m[1]);}
 const core=list(S,"core21"),good=list(S,"goodShort"),choices=list(S,"sourceChoices"),seeds=list(S,"longSeeds");
 ck("core",eq(core,data.core21)&&eq(core,[9,5,13,6,8,7,9,13,12,5,16]));
 ck("good_short",eq(good,data.good_short)&&eq(good,[6,7,9,10,13,15]));
 ck("source_choices",eq(choices,data.source_choices)&&eq(choices,[0,1,3,4,7,9,10,12,13,16,18]));
 ck("long70",seeds.length===70&&eq(seeds,data.long_seeds));
 ck("source20",S.includes("def source20 (v : Nat) : List Nat := [12,15,9,3,3,14,2,16,15,15,9,6,v]"));
 ck("source20Long",S.includes("def source20Long (v w : Nat) : List Nat := source20 v ++ [w]"));
 const a=data.short_scalar_cases,l=data.long_scalar_cases;
 ck("short38_complete",a.length===38&&new Set(a.map(x=>x.v+":"+x.c)).size===38&&a.every(x=>Number.isInteger(x.v)&&x.v>=0&&x.v<19&&(x.c===0||x.c===1)));
 ck("short_saved_image",a.every(x=>x.target.length===12&&eq(x.target.slice(0,11),core)&&x.target[11]>=6&&x.target[11]<=16));
 ck("short_saved_inverse",eq([...new Set(a.filter(x=>good.includes(x.target[11])).map(x=>x.v))].sort((a,b)=>a-b),choices));
 ck("long418_complete",l.length===418&&new Set(l.map(x=>x.v+":"+x.w+":"+x.c)).size===418&&l.every(x=>choices.includes(x.v)&&Number.isInteger(x.w)&&x.w>=0&&x.w<19&&(x.c===0||x.c===1)));
 ck("long_retention_field",l.every(x=>x.retained===good.includes(x.target[11])));
 const kept=new Set(l.filter(x=>x.retained).map(x=>JSON.stringify(x.target))),seedSet=new Set(seeds.map(JSON.stringify));
 ck("long_saved_image",kept.size===70&&seedSet.size===70&&[...kept].every(x=>seedSet.has(x)));
 ck("tail_list_exclusion",[14,2,8].every(x=>!choices.includes(x)));
 const p0=list(B,"latePart0"),p1=list(B,"latePart1"),old=p0.concat(p1),extra=list(U,"extra"),all=list(U,"at53");
 ck("old15_complete",p0.length===8&&p1.length===7&&eq(old,data.late_rows));
 ck("shared18_complete",all.length===18&&eq(all,shared.late_rows)&&eq(all,shared.stages.at(-1).states));
 ck("extra3_complete",eq(extra,[[12,10,5,6,5,1],[12,10,5,6,5,2],[12,10,5,6,6,3]]));
 const union=new Set(old.concat(extra).map(JSON.stringify));ck("shared_cover_union",union.size===18&&all.every(x=>union.has(JSON.stringify(x))));
 for(let i=0;i<2;i++)ck("finite20part:"+i,B.includes("private theorem checkedLatePart"+i+" :\n    latePart"+i+".all (fun q => decide (cyclicPrefixChainB 20 53 q = false)) = true := by\n  decide +kernel"));
 ck("finite20extra",U.includes("extra.all (fun q => decide (cyclicPrefixChainB 20 53 q = false)) = true := by\n  decide +kernel"));
 ck("finite_cover",U.includes("at53.all (fun q => decide (q ∈ Terminal20TwelfthSixBoundary.at53 ∨ q ∈ extra)) = true := by\n  decide +kernel"));
 ck("old_glue",B.includes("simp only [at53, List.all_append, checkedLatePart0, checkedLatePart1, Bool.and_true]")&&B.includes("exact of_decide_eq_true (List.all_eq_true.mp allLate q hq)"));
 ck("shared_glue",U.includes("exact Terminal20TwelfthSixBoundary.covered_chain_false q old")&&U.includes("exact of_decide_eq_true (List.all_eq_true.mp checkedExtra q added)"));
 for(const[s,label,n,k]of[[B,"necessary",12,5],[B,"old_impossible",20,6],[U,"shared_impossible",20,6]]){
  ck(label+":actual_room",s.includes("have room : movingCount "+n+" (b+53) < "+k+" := by"));
  ck(label+":actual_physical",s.includes("caps_cyclic_prefix_chain width rows hc "+n+" (b+53) "+k+" ht hw"+k+" room"));
  ck(label+":checker_port80",s.includes("cyclicPrefixChainB_add80 "+n+" 53 q (by decide)"));
  ck(label+":checker_port160",s.includes("cyclicPrefixChainB_add160 "+n+" 53 q (by decide)"));
  ck(label+":same_row",s.includes("(rows.getD (b+53) []).take "+k));
  ck(label+":within_ports",53+n<80);
 }
 const necessary=declarations.find(x=>x.name==="caps_fifth_necessary"),oldCut=declarations.find(x=>x.module===inputs.boundary.module&&x.name==="caps_late_impossible"),sharedCut=declarations.find(x=>x.module===inputs.shared.module&&x.name==="caps_late_impossible");
 ck("necessary_no_late_premise",!necessary.full_type.includes("hcover")&&necessary.full_type.includes("(hw5 : 5 ≤ width)"));
 ck("impossible_exact_width",oldCut.full_type.includes("(hw6 : 6 ≤ width)")&&sharedCut.full_type.includes("(hw6 : 6 ≤ width)"));
 ck("no_extra_branch_premises",[necessary,oldCut,sharedCut].every(x=>!/(?:h20|h21|h27|h36|Terminal53Profile|pairDomain)/.test(x.full_type)));
 const apiNames=["partialRaw","caps_cyclic_prefix_chain","cyclicPrefixChainB_add80","cyclicPrefixChainB_add160","movingCount","cyclicPrefixChainB"],apis=api.filter(x=>apiNames.includes(x.name));
 ck("all6_prior_apis",apis.length===6);
 ck("physical_contract",apis.find(x=>x.name==="caps_cyclic_prefix_chain").full_type.includes("(hr : movingCount n t<d)"));
 ck("port80_contract",apis.find(x=>x.name==="cyclicPrefixChainB_add80").full_type.includes("(ht : t+n<160)"));
 ck("port160_contract",apis.find(x=>x.name==="cyclicPrefixChainB_add160").full_type.includes("(ht : t+n<80)"));
 return{schema:"p196-root-three-six-suppliers-independent-comparison-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY":"FAIL",checks,sources:Object.entries(inputs).map(([role,x])=>({role,module:x.module,source:x.pin,status:"NOT_INVOKED"})),declarations,called_apis:apis,saved_scalar_projection:{short:a,long:l,long_seeds:seeds},boundary_lists:{original15:old,extra3:extra,shared18:all},counts:{sources:3,declarations:declarations.length,public_theorems:declarations.filter(x=>x.kind==="theorem"&&x.visibility==="public").length,short_saved_cases:a.length,long_saved_cases:l.length},qualification:"Independent coverage of the three root-authored suppliers only. Parent owns the other173 Frontier sources. Saved scalar and terminal lists were projected and compared without evaluating partialRaw, cyclicPrefixChainB, any transition model, census, Lean or kernel. No successful-source recompilation."};
}

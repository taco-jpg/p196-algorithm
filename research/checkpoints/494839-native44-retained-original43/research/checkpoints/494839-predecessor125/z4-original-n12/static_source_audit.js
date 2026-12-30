function(H,files,data,boundary,partitions,decls,closure,calledApis,finiteBuilder,actualBuilder,rootGenerator,terminalSource,pairSource,oldOriginalType){
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function ck(id,pass,detail){checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});if(!pass)throw Error(id);}
 const byPath=Object.fromEntries(files.map(x=>[x.path,x])),rebuilt=finiteBuilder(data.json,boundary.text);
 const actual=files.find(x=>x.module.endsWith(".Terminal20TwelveTwelfthFourCut"));
 ck("exact53-source-files",files.length===53&&Object.keys(byPath).length===53);
 ck("finite-reconstruction-count",Object.keys(rebuilt.files).length===52);
 for(const f of files){
  ck("source-pin:"+f.path,eq(H.pin(f.text),f.pin));
  ck("archival-extension:"+f.path,f.path.endsWith(".lean.txt"));
  ck("source-reconstruction:"+f.path,f.text===(f===actual?actualBuilder():rebuilt.files[f.path]));
  ck("namespace:"+f.path,f.text.includes("namespace "+f.module.replace(/^P196\./,"")+"\n"));
  ck("no-forbidden-proof:"+f.path,!/\b(sorry|admit|native_decide|axiom)\b/.test(f.text.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
  ck("deterministic-options:"+f.path,f.text.includes("set_option autoImplicit false")&&f.text.includes("set_option Elab.async false"));
 }
 ck("unchanged-root-boundary",byPath["Terminal20TwelfthFourBoundary.lean.txt"].text===boundary.text);
 ck("complete-partition-generator-match",eq(rebuilt.partitions,partitions));
 const stagesOut=[];let totalParts=0,totalSourceRows=0,totalEdges=0;
 for(const [key,label,end,initial,p]of[["first_bad_cover","Short",36,12,"s"],["second_cover","Long",53,13,"l"]]){
  const stages=data.json[key].stages,level=byPath["Terminal21TwelfthFour"+label+"Levels.lean.txt"].text;
  ck("complete-phases:"+label,stages.length===end-20&&stages.every((x,i)=>x.phase===21+i));
  for(let i=0;i<stages.length;i++){
   const st=stages[i],depth=initial-Math.floor((st.phase-21)/4);
   const line=level.split("\n").find(x=>x.startsWith("def "+p+"Tree"+st.phase+" "));
   ck("tree-present:"+label+st.phase,!!line);
   const rows=[...line.matchAll(/\[[0-9,]+\]/g)].map(x=>JSON.parse(x[0]));
   ck("exact-saved-tree:"+label+st.phase,eq(rows,st.states));
   ck("tree-node-count:"+label+st.phase,(line.match(/\.node /g)||[]).length===st.states.length);
   ck("tree-empty-count:"+label+st.phase,(line.match(/\.empty/g)||[]).length===st.states.length+1);
   ck("saved-row-widths:"+label+st.phase,st.states.every(q=>q.length===depth&&q.every(x=>Number.isInteger(x)&&x>=0&&x<=18)));
   ck("saved-row-uniqueness:"+label+st.phase,new Set(st.states.map(q=>JSON.stringify(q))).size===st.states.length);
   ck("saved-edge-index-domain:"+label+st.phase,i===0?st.edges.length===0:st.edges.every(e=>e.length===3&&Number.isInteger(e[0])&&e[0]>=0&&e[0]<stages[i-1].states.length&&(e[1]===0||e[1]===1)&&Number.isInteger(e[2])&&e[2]>=0&&e[2]<st.states.length));
   totalEdges+=st.edges.length;stagesOut.push({cover:label,phase:st.phase,depth,rows:st.states.length,edges:st.edges.length,states_pin:H.pin(JSON.stringify(st.states)+"\n"),edges_pin:H.pin(JSON.stringify(st.edges)+"\n")});
   if(i===stages.length-1)continue;
   const part=partitions.find(x=>x.cover===label.toLowerCase()&&x.phase===st.phase),step=byPath["Terminal21TwelfthFour"+label+"Step"+st.phase+".lean.txt"].text;
   ck("saved-partition-count:"+label+st.phase,part.source_count===st.states.length&&part.parts.length===Math.ceil(st.states.length/8));
   ck("saved-partition-concatenation:"+label+st.phase,eq(part.parts.flatMap(x=>x.rows),st.states));
   let cursor=0;
   for(const x of part.parts){
    ck("partition-bound:"+label+st.phase+":"+x.name,x.start===cursor&&x.count===x.rows.length&&x.count>0&&x.count<=8);
    ck("literal-part:"+label+st.phase+":"+x.name,step.includes("private def "+x.name+" : List (List Nat) := "+JSON.stringify(x.rows)+"\n"));
    const expected="private theorem "+x.name+"_step :\n    treeStepClaim "+st.phase+" "+x.name+" "+p+"Tree"+(st.phase+1)+" ("+label.toLowerCase()+"Guard "+(st.phase+1)+") := by\n  unfold treeStepClaim\n  decide +kernel";
    ck("complete-kernel-part:"+label+st.phase+":"+x.name,step.includes(expected));cursor+=x.count;
   }
   totalParts+=part.parts.length;totalSourceRows+=st.states.length;
   const next=st.phase+1,nextDepth=initial-Math.floor((next-21)/4),call="exact caps_tree_forward_mem width rows hc b hb "+st.phase+" (by decide)\n      "+depth+" (by decide) hw"+depth+" "+p+"At"+st.phase+" "+p+"Tree"+next+" ("+label.toLowerCase()+"Guard "+next+")\n      reach"+st.phase+" guard"+next+" "+label.toLowerCase()+"Step"+st.phase;
   ck("same-row-transport:"+label+st.phase,actual.text.includes(call));
   ck("retained-width:"+label+st.phase,nextDepth===depth-(st.phase%4===0?1:0));
  }
 }
 ck("47-transitions",partitions.length===47);ck("1416-pieces",totalParts===1416);ck("11196-source-rows",totalSourceRows===11196);ck("18416-recorded-edges",totalEdges===18416);
 ck("short-empty36",data.json.first_bad_cover.stages.at(-1).states.length===0);
 ck("57-full-long-seeds",data.json.second_cover.stages[0].states.length===57);
 ck("121-final-prefixes",data.json.second_cover.stages.at(-1).states.length===121);
 ck("late-input-exact",eq(data.json.late_union.stages[0].states,data.json.second_cover.stages.at(-1).states));
 ck("late-empty65",data.json.late_union.stages.at(-1).phase===65&&data.json.late_union.stages.at(-1).states.length===0);
 const lateParts=[...boundary.text.matchAll(/^def latePart(\d+) : List \(List Nat\) := (\[\[.*\]\])$/gm)].map(x=>({index:Number(x[1]),rows:JSON.parse(x[2])}));
 ck("16-late-pieces",lateParts.length===16&&lateParts.every((x,i)=>x.index===i&&x.rows.length===(i===15?1:8)));
 ck("exact121-boundary-order",eq(lateParts.flatMap(x=>x.rows),data.json.second_cover.stages.at(-1).states));
 ck("late-checker12-fixed",lateParts.every(x=>boundary.text.includes("latePart"+x.index+".all (fun q => decide (cyclicPrefixChainB 12 53 q = false)) = true")));
 const guards=actual.text.split("\n").filter(x=>x.trimStart().startsWith("change ")&&x.includes("&&"));
 ck("47-explicit-guard-targets",guards.length===47);
 for(let k=0;k<guards.length;k++){const t=guards[k].trim().slice(7),m=t.match(/^(.*)=true$/);ck("guard-true-equality:"+k,!!m);const lhs=m[1].trim();let depth=0,closed=false,valid=lhs[0]==="("&&lhs.at(-1)===")";for(let i=0;i<lhs.length;i++){if(lhs[i]==="(")depth++;if(lhs[i]===")")depth--;if(depth<0)valid=false;if(depth===0&&i<lhs.length-1)closed=true;}ck("entire-bool-parenthesized:"+k,valid&&depth===0&&!closed);}
 const original=decls.find(x=>x.name==="caps_phase20_low_twelve_twelfth_not_four");
 ck("original16-binders-hw11",original.full_type===oldOriginalType.replace("not_seven","not_four").replace("getD 11 0 ≠ 7 ","getD 11 0 ≠ 4 "));
 ck("no-width14-twelfth-dependency",!files.some(f=>/^import .*(WidthFourteen|TwelfthConstraint|TwelfthSupport|TwelfthNine|TwelfthSeven|TwelfthThree)/m.test(f.text)));
 ck("scalar38-saved-records",data.json.scalar_cases.length===38&&data.json.scalar_cases.every((x,i)=>x.v===Math.floor(i/2)&&x.c===i%2&&x.dst.length===12&&eq(x.dst.slice(0,11),data.json.core21)&&x.dst[11]>=4&&x.dst[11]<=14));
 const terminalLiteral=rootGenerator.text.match(/const TERMINAL_DOMAINS=(.*);\n/),pairLiteral=rootGenerator.text.match(/const PAIR_DOMAIN=(.*);\n/);
 ck("root-literal-domains-present",!!terminalLiteral&&!!pairLiteral);
 const terminalJSON=JSON.parse(terminalLiteral[1]);
 for(const x of terminalSource.text.matchAll(/^  \| (4[5-9]|5[0-3]) => (\[\[.*\]\])$/gm))ck("accepted-terminal-literal:"+x[1],eq(terminalJSON[x[1]],JSON.parse(x[2])));
 const pairDef=pairSource.text.match(/def pairDomain : List \(Nat × Nat\) :=\s*(\[[\s\S]*?\])\s*\n/)[1];
 const pairs=[...pairDef.matchAll(/\((\d+),(\d+)\)/g)].map(x=>[Number(x[1]),Number(x[2])]);
 ck("accepted10-pair-literal",eq(pairs,JSON.parse(pairLiteral[1]))&&pairs.length===10);
 ck("closed-import-graph",closure.unresolved.length===0&&closure.total_modules===285&&closure.prior_modules===232&&closure.selected_modules.length===53);
 const seen=new Set();for(const module of closure.selected_build_order){ck("build-order:"+module,closure.graph[module].filter(x=>closure.selected_modules.includes(x)).every(x=>seen.has(x)));seen.add(module);}
 ck("30-exact-called-apis",calledApis.count===30&&calledApis.declarations.length===30);
 for(const d of calledApis.declarations){ck("api-complete-pin:"+d.source_module+"."+d.name,eq(H.pin(d.full_type+d.full_body),d.complete));}
 ck("3073-complete-declarations",decls.length===3073);
 const prints=files.flatMap(f=>[...f.text.matchAll(/^#print axioms ([A-Za-z0-9_.]+)/gm)].map(x=>({module:f.module,name:x[1]})));
 ck("104-public-print-audits",prints.length===104&&decls.filter(d=>d.visibility==="public"&&d.kind==="theorem").length===104);
 for(const x of prints)ck("print-declaration:"+x.module+"."+x.name,decls.some(d=>d.module===x.module&&d.name===x.name&&d.visibility==="public"&&d.kind==="theorem"));
 return {schema:"p196-twelfth-four-static-source-data-audit-v1",status:"PASS_SOURCE_DATA_IDENTITY_ONLY_NOT_INVOKED",check_count:checks.length,all_pass:true,checks,stages:stagesOut,source_files:53,full_declarations:3073,public_theorems:104,finite_parts:totalParts,finite_stages:47,recorded_source_rows:totalSourceRows,recorded_edges:totalEdges,called_apis:30,all47_guard_targets_fully_parenthesized:true,subject_execution:false,original_dependency_recompiles:0,transition_or_census_recomputation:false,root_model_generator_executed:false,qualification:"This audit checks byte identities, saved-list/index structure, complete source generation and API text. Kernel certificates and all new actual proofs remain uninvoked."};
}

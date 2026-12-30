function reviewRemaining150Inputs(flat,parameters,prior,boundary,program,oldProgram,specText) {
 const checks={},summaries=[];let total=0;
 const check=(category,ok,detail)=>{if(!ok)throw Error(category+":"+JSON.stringify(detail));checks[category]=(checks[category]||0)+1;total++;};
 const stages=new Map(flat.filter(s=>s.phase>=22&&s.phase<=53).map(s=>[s.phase,s]));
 check("exact_32_stages",stages.size===32);
 let savedEdges=0,oldSlots=0,duplicateRowAliases=0;
 for(let t=22;t<=53;t++){
  const s=stages.get(t);check("stage_exists",!!s,t);oldSlots+=s.states.length;
  const seenRows=new Set(s.states.map(q=>q.join(",")));duplicateRowAliases+=s.states.length-seenRows.size;
  for(let i=0;i<s.states.length;i++)check("old_row_shape",s.states[i].length===12-Math.floor((t-21)/4)&&s.states[i].every(x=>Number.isInteger(x)&&x>=0&&x<=18),[t,i]);
  let n=0;
  if(t>22){
   const prev=stages.get(t-1),keys=new Set();
   for(let e=0;e<s.edges.length;e++){
    const [i,c,j]=s.edges[e];savedEdges++;n++;
    check("saved_edge_indices",Number.isInteger(i)&&i>=0&&i<prev.states.length&&Number.isInteger(j)&&j>=0&&j<s.states.length&&(c===0||c===1),[t,e]);
    const key=2*i+c;check("saved_edge_determinism",!keys.has(key),[t,e]);keys.add(key);
    check("saved_edge_depth",s.states[j].length===prev.states[i].length-((t-1)%4===0?1:0),[t,e]);
   }
  }
  summaries.push({phase:t,rows:s.states.length,distinct_rows:seenRows.size,aliases:s.states.length-seenRows.size,edges:n,old_depth:s.states[0].length});
 }
 check("parameters150",parameters.length===150);
 const initial=stages.get(22),rows=new Map(initial.states.map((p,i)=>[p.join(","),i]));
 check("unique_initial_rows",rows.size===initial.states.length);
 const labels=new Set(),parameterChecks=[];
 for(let i=0;i<parameters.length;i++){
  const p=parameters[i],label=[p.V,p.K,p.x,p.y].join(",");
  check("unique_parameter",!labels.has(label),i);labels.add(label);
  check("parameter_row",p.row.length===12&&p.row[10]===p.x&&p.row[11]===p.y&&rows.has(p.row.join(",")),i);
  parameterChecks.push({parameter:[p.V,p.K,p.x,p.y],old_index:rows.get(p.row.join(",")),width13_from_y:![2,8,14].includes(p.y)});
 }
 check("prior_empty45",prior.first_empty_phase===45&&prior.counts.remaining===0&&prior.levels.at(-1).phase===45&&prior.levels.at(-1).nodes.length===0);
 let priorCount=0;const priorKeys=new Set(),priorSummaries=[];
 for(const l of prior.levels){
  check("prior_phase",l.phase>=22&&l.phase<=45,l.phase);const s=stages.get(l.phase);
  for(let i=0;i<l.nodes.length;i++){
   const n=l.nodes[i],key=l.phase+"/"+n.old_index+"/"+n.extra;
   check("prior_exact_projection",Number.isInteger(n.old_index)&&n.old_index>=0&&n.old_index<s.states.length&&Number.isInteger(n.extra)&&n.extra>=0&&n.extra<=18&&JSON.stringify(n.row)===JSON.stringify(s.states[n.old_index].concat([n.extra])),[l.phase,i]);
   check("prior_unique",!priorKeys.has(key),[l.phase,i]);priorKeys.add(key);priorCount++;
  }
  priorSummaries.push({phase:l.phase,nodes:l.nodes.length,edges:l.edges.length});
 }
 check("prior8898",priorCount===8898&&priorCount===prior.counts.states);
 const leftText=specText.split("def leftRows : List (List Nat) :=")[1].split("def leftRow")[0].trim();
 const left=JSON.parse(leftText);
 check("full_leftRows_binding",JSON.stringify(left)===JSON.stringify(boundary.inputs.leftRows));
 check("leftRows_shape",left.length===8&&left.every(r=>r.length===20));
 const body=(s,name)=>s.match(new RegExp("const "+name+"=[^\\n]+"))?.[0];
 for(const name of ["norm","low"])check("unchanged_"+name,body(program,name)===body(oldProgram,name));
 const expression="const qnext=(q+L)%10+(t%2===1?(q+eta)%10:(p.at(-1)+c)%10);";
 check("unchanged_last_cell_formula",program.includes(expression)&&oldProgram.includes(expression));
 check("nested_inward_formula",program.includes("const c=Math.floor((q+eta)/10)"));
 check("strict_forward_recursion",program.includes("alive(t+1,j,qnext)"));
 check("terminal53_freely_live",program.includes("if(t===lastPhase){m.live[i]|=bit;counts.terminal_states++;return true;}"));
 check("nineteen_initial_coefficients",program.includes("for(let q=0;q<19;q++)"));
 check("two_inward_carries",program.includes("for(let eta=0;eta<2;eta++)"));
 check("stored_positive_eta",program.includes("if(eta===1)m.witness_eta_one[i]|=bit"));
 check("memo_prior_scope",program.includes("m.visited[n.old_index]|=bit;m.prior_dead[n.old_index]|=bit"));
 check("width_tail_flag",program.includes("const internal=![2,8,14].includes(p.y)"));
 check("no_subject_eval",!program.includes("eval(")&&!program.includes("M.next")&&!program.includes("fetch("));
 return{schema:"P196.remaining150-static-input-and-source-comparison.v1",status:"PASS_STATIC_ONLY_DP_NOT_INVOKED_BY_REVIEWER",checks,counts:{checks:total,source_phases:32,saved_old_rows:oldSlots,saved_edges:savedEdges,duplicate_row_aliases_preserved:duplicateRowAliases,prior_dead_states:priorCount,root_labels:parameters.length,root_extra_candidates:150*19,maximum_memo_states:19*oldSlots,maximum_new_transition_attempts:2*19*(oldSlots-stages.get(53).states.length)},stage_summaries:summaries,prior_summaries:priorSummaries,parameters:parameterChecks,execution_scope:{subject_program_invoked:false,old_lift_invoked:false,transition_arithmetic_evaluated:false,enumeration:false}};
}
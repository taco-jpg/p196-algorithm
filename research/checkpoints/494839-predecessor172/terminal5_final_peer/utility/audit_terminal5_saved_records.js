function auditTerminalFiveSavedRecords(arg, pin) {
  "use strict";
  const checks=[],components=[];
  const canonical=v=>Array.isArray(v)?"["+v.map(canonical).join(",")+"]":v&&typeof v==="object"?"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canonical(v[k])).join(",")+"}":JSON.stringify(v);
  const eq=(a,b)=>canonical(a)===canonical(b);
  function ck(key,ok){checks.push({key,pass:!!ok});if(!ok)throw Error("Static comparison failed: "+key);}
  const d=arg.data,prior=arg.prior,old=prior.old_positive_states;
  const oldMap=new Map(old.map(r=>[r.phase+":"+r.old_index,r]));
  ck("old.152.unique",old.length===152&&oldMap.size===152);
  ck("old.result.identity",eq(d.inputs.shorter, {...prior.complete_old_result,path:"semantic_terminal79_execution/RESULT_DATA.json"}));
  ck("current.raw.identity",eq(pin(arg.raw),arg.expectedRaw));
  ck("current.complete",d.complete===true&&d.status==="COMPUTATIONAL_ONLY_NOT_LEAN_VERIFIED");
  ck("current.scope.no_replays",d.old_terminal_census_replays===0&&d.incoming_enumerations===0&&d.old_edge_predicate_evaluations===0&&d.Lean_invocations===0);
  ck("layers.exact_horizon",eq(d.layers.map(l=>l.phase),Array.from({length:15},(_,i)=>65+i)));
  const layerMap=new Map(d.layers.map(l=>[l.phase,l]));
  const stateMaps=new Map(),edgeMaps=new Map(),phaseRecords=[];
  let states=0,obligations=0,oldReject=0,oldNegative=0,completeEdges=0;
  for(const l of d.layers){
    const t=l.phase,op=old.filter(r=>r.phase===t),key=(i,x)=>i+":"+x;
    const expected=[];for(const o of op)for(let x=0;x<19;x++)expected.push(key(o.old_index,x));
    ck("phase"+t+".full_old_positive_product",eq(l.states.map(s=>key(s.old_index,s.extra)),expected));
    ck("phase"+t+".old_count",op.length===prior.positive_layer_counts[t-65]);
    const sm=new Map(l.states.map(s=>[key(s.old_index,s.extra),s]));
    ck("phase"+t+".state_unique",sm.size===l.states.length);
    stateMaps.set(t,sm);
    const em=new Map(l.obligations.map(e=>[e.old_source+":"+e.extra+":"+e.inward,e]));
    ck("phase"+t+".obligation_unique",em.size===l.obligations.length);edgeMaps.set(t,em);
    ck("phase"+t+".both_bit_count",l.obligations.length===(t===79?0:2*l.states.length));
    for(const s of l.states){
      const o=oldMap.get(t+":"+s.old_index),id="state."+t+"."+key(s.old_index,s.extra);
      ck(id+".full_prefix",!!o&&eq(s.prefix,[...o.prefix,s.extra]));
      ck(id+".bounds",Number.isInteger(s.extra)&&s.extra>=0&&s.extra<=18&&s.prefix.every(n=>Number.isInteger(n)&&n>=0&&n<=18));
      ck(id+".depth",s.prefix.length===5-(Math.floor((t-1)/4)-16));
      ck(id+".status_type",typeof s.live==="boolean"&&(s.chosen===null||s.chosen===0||s.chosen===1));
      if(t===79){
        ck(id+".terminal_exact",s.live===([11,16].includes(s.extra)&&eq(o.prefix,[8])));
        ck(id+".terminal_no_outgoing",s.chosen===null);
      }
    }
    states+=l.states.length;obligations+=l.obligations.length;
  }
  for(const l of d.layers){
    const t=l.phase,sm=stateMaps.get(t),em=edgeMaps.get(t),rows=[];
    for(const s of l.states){
      const o=oldMap.get(t+":"+s.old_index),joined=[];
      if(t<79)for(let eta=0;eta<2;eta++){
        const id="edge."+t+"."+s.old_index+"."+s.extra+"."+eta;
        const e=em.get(s.old_index+":"+s.extra+":"+eta),carry=Math.floor((s.extra+eta)/10);
        ck(id+".exists",!!e);
        ck(id+".same_induced_carry",e.old_inward===carry&&e.old_obligation_index===2*s.old_index+carry);
        const oe=o.stored_both_bit_obligations[carry];
        ck(id+".whole_old_reference",oe.source_index===s.old_index&&oe.inward===carry);
        const passed=oe.partial_edge===true&&oe.target_head_guard===true;
        const targetOld=passed?oldMap.get((t+1)+":"+oe.target_index):undefined;
        const wanted=!passed?"INHERITED_SHORT_EDGE_REJECTED":!targetOld?"INHERITED_SHORT_TARGET_NEGATIVE":"COMPLETE_LONG_EDGE";
        ck(id+".recorded_status",e.status===wanted);
        let target=null;
        if(wanted==="INHERITED_SHORT_EDGE_REJECTED"){
          oldReject++;ck(id+".no_target_claim",!("target_live" in e)&&!("target_extra" in e));
        }else if(wanted==="INHERITED_SHORT_TARGET_NEGATIVE"){
          oldNegative++;ck(id+".same_negative_target",e.old_target===oe.target_index&&!("target_live" in e)&&!("target_extra" in e));
        }else{
          completeEdges++;
          ck(id+".target_index",e.old_target===oe.target_index);
          ck(id+".target_extra_bound",Number.isInteger(e.target_extra)&&e.target_extra>=0&&e.target_extra<=18);
          target=stateMaps.get(t+1).get(e.old_target+":"+e.target_extra);
          ck(id+".target_exists",!!target);
          ck(id+".same_shorter_target",eq(target.prefix.slice(0,-1),oe.target)&&eq(targetOld.prefix,oe.target));
          ck(id+".same_saved_child_label",e.target_live===target.live);
        }
        joined.push({record:e,exact_old_obligation:oe,target});
      }
      if(t<79){
        const good=joined.filter(j=>j.record.status==="COMPLETE_LONG_EDGE"&&j.record.target_live).map(j=>j.record.inward);
        ck("state."+t+"."+s.old_index+"."+s.extra+".backward_label",s.live===(good.length>0));
        ck("state."+t+"."+s.old_index+"."+s.extra+".chosen_record",s.chosen===(good.length?good[0]:null));
      }
      rows.push({state:s,exact_old_source:o,joined});
    }
    phaseRecords.push({phase:t,states:l.states.length,edges:l.obligations.length,live:l.states.filter(s=>s.live).length});
    components.push({path:"comparison/phase"+t+".json",value:{schema:"p196-terminal5-stored-phase-comparison-v1",phase:t,records:rows,transition_predicate_calls:0,search_calls:0}});
  }
  ck("counts.states",states===2888&&d.stats.new_states===states);
  ck("counts.both_bits",obligations===5738&&d.stats.new_transition_choices===obligations);
  ck("counts.inherited_rejections",oldReject===19&&d.stats.old_edge_rejections_reused===oldReject);
  ck("counts.inherited_negative",oldNegative===969&&d.stats.old_target_negatives_reused===oldNegative);
  ck("counts.new_recorded_edges",completeEdges===4750&&d.stats.accepted_long_edges===completeEdges&&d.stats.new_full_prefix_evaluations===completeEdges);
  const initial=d.layers[0].states.map(s=>({old_root_index:s.old_index,extra:s.extra,prefix:s.prefix,feasible:s.live}));
  ck("roots.exact_saved_initial_states",eq(d.roots,initial));
  const positive=d.roots.filter(r=>r.feasible),negative=d.roots.filter(r=>!r.feasible);
  ck("roots.counts",eq(d.counts,{old_roots_reused_negative:6814,old_positive_roots:45,new_roots:855,positive:338,negative:517,unknown:0})&&positive.length===338&&negative.length===517);
  ck("witnesses.exact_positive_keys",eq(d.witnesses.map(w=>[w.old_root_index,w.extra]),positive.map(r=>[r.old_root_index,r.extra])));
  const witnessComparisons=[];
  for(let wi=0;wi<d.witnesses.length;wi++){
    const w=d.witnesses[wi],id="witness."+wi;
    ck(id+".horizon",eq(w.path.map(x=>x.phase),Array.from({length:15},(_,i)=>65+i)));
    ck(id+".initial_key",w.path[0].old_index===w.old_root_index&&w.path[0].extra===w.extra);
    const joins=[];
    for(let j=0;j<15;j++){
      const a=w.path[j],s=stateMaps.get(a.phase).get(a.old_index+":"+a.extra);
      ck(id+".state"+j,eq(a,{phase:a.phase,...s})&&a.live===true);
      if(j<14){
        const e=edgeMaps.get(a.phase).get(a.old_index+":"+a.extra+":"+a.chosen),b=w.path[j+1];
        ck(id+".shared_edge"+j,e.status==="COMPLETE_LONG_EDGE"&&e.target_live===true&&e.old_target===b.old_index&&e.target_extra===b.extra);
        joins.push({source:a,edge:e,target:b});
      }else ck(id+".seam",eq(a.prefix,[8,11])||eq(a.prefix,[8,16]));
    }
    witnessComparisons.push({witness:w,joins});
  }
  components.push({path:"comparison/all338-witnesses.json",value:{schema:"p196-terminal5-all-saved-positive-witnesses-v1",records:witnessComparisons,search_calls:0}});
  const domains=[];
  for(const o of old.filter(r=>r.phase===65)){
    const roots=d.roots.filter(r=>r.old_root_index===o.old_index);
    const yes=roots.filter(r=>r.feasible).map(r=>r.extra),no=roots.filter(r=>!r.feasible).map(r=>r.extra);
    ck("oldroot."+o.old_index+".extension_nonempty",yes.length>0);
    domains.push({negative_extras:no,old_index:o.old_index,positive_extras:yes,prefix:o.prefix});
  }
  ck("custody.domains",eq(domains,arg.custody.ROOT_EXTENSION_DOMAINS));
  const selected=[],seen=new Set();
  for(const w of d.witnesses)if(!seen.has(w.old_root_index)){seen.add(w.old_root_index);selected.push(w);}
  ck("selected.whole_original_records",selected.length===45&&eq(selected,arg.selected.records)&&arg.selected.original_result===arg.expectedRaw.git_blob);
  const sourceByName=new Map(arg.sources.map(r=>[r.path,r]));
  const ownDeclarations=[],sourceComparisons=[],prints=[];
  const expectedImports={
    "Terminal65FifthLiftSpec.lean.txt":["P196.W20ScalarT240.ExceptionalPrefix","P196.W20ScalarT240.HeadDomains"],
    "FifthLiftWitness.lean.txt":["P196.W20ScalarT240.Terminal65FifthLiftSpec"],
    "FifthLiftPositive00.lean.txt":["P196.W20ScalarT240.FifthLiftWitness"],
    "FifthLiftPositive01.lean.txt":["P196.W20ScalarT240.FifthLiftWitness"],
    "FifthLiftPositive02.lean.txt":["P196.W20ScalarT240.FifthLiftWitness"],
    "FifthLiftAllRetainedRoots.lean.txt":["P196.W20ScalarT240.FifthLiftPositive00","P196.W20ScalarT240.FifthLiftPositive01","P196.W20ScalarT240.FifthLiftPositive02"]
  };
  for(const f of arg.sources){
    ck("source."+f.path+".pin",eq(pin(f.text),f.pin));
    const auth=arg.authorApi.sources.find(x=>x.path===f.path);
    ck("source."+f.path+".author_full",!!auth&&auth.complete_source===f.text&&eq(auth.source,f.pin));
    const imports=Array.from(f.text.matchAll(/^import (.+)$/gm),m=>m[1]);
    ck("source."+f.path+".imports",eq(imports,expectedImports[f.path]));
    ck("source."+f.path+".forbidden_absent",!/\b(sorry|admit|axiom|native_decide|unsafe|run_tac)\b/.test(f.text));
    const namespace=f.text.match(/^namespace (.+)$/m)[1];
    const matches=Array.from(f.text.matchAll(/^(def|theorem|structure) ([A-Za-z0-9_']+)\b/gm));
    for(let i=0;i<matches.length;i++){
      const m=matches[i],start=m.index;
      let end=i+1<matches.length?matches[i+1].index:f.text.length;
      const tail=f.text.slice(start,end),cuts=[tail.indexOf("\n#print"),tail.indexOf("\nend "),tail.indexOf("\n\n/--")].filter(x=>x>=0);
      if(cuts.length)end=start+Math.min(...cuts);
      const full=f.text.slice(start,end),separator=m[1]==="structure"?"where":":=",at=full.indexOf(separator);
      ck("declaration."+namespace+"."+m[2]+".boundary",at>=0);
      ownDeclarations.push({module:"P196.W20ScalarT240."+f.path.replace(".lean.txt",""),source:f.pin,name:namespace+"."+m[2],kind:m[1],type:full.slice(0,at),separator,body:full.slice(at+separator.length),full,full_pin:pin(full)});
    }
    const names=matches.map(x=>x[2]),ps=Array.from(f.text.matchAll(/^#print axioms (\w+)$/gm),m=>m[1]);
    ck("source."+f.path+".declared_names",eq(names,auth.declared_names));
    ck("source."+f.path+".print_names",eq(ps,auth.printed_names));
    prints.push(...ps.map(x=>namespace+"."+x));sourceComparisons.push({path:f.path,pin:f.pin,imports,namespace,declared_names:names,printed_names:ps});
  }
  ck("sources.declaration_count",ownDeclarations.length===17&&arg.authorApi.new_declarations===17);
  ck("sources.print_count",prints.length===8);
  const literalRecords=[];
  for(let g=0;g<3;g++){
    const name="FifthLiftPositive"+String(g).padStart(2,"0")+".lean.txt",text=sourceByName.get(name).text;
    const entryText=text.slice(text.indexOf("def entries : List Witness := ["),text.indexOf("\ntheorem checked"));
    const entries=Array.from(entryText.matchAll(/⟨([^⟩]+)⟩/g),m=>JSON.parse("["+m[1]+"]"));
    ck(name+".fifteen_entries",entries.length===15);
    ck(name+".kernel_proof_source",text.includes("theorem checked : entries.all witnessB=true := by decide +kernel"));
    for(let j=0;j<15;j++){
      const w=selected[g*15+j],want=[w.path[0].prefix.slice(0,-1),w.extra,w.path.map(s=>s.prefix),w.path.slice(0,-1).map(s=>s.chosen)];
      ck(name+".entry"+j+".exact_saved_path",eq(entries[j],want));
      literalRecords.push({module:name,entry:j,full_literal:entries[j],original_record:w});
    }
  }
  const aggregate=sourceByName.get("FifthLiftAllRetainedRoots.lean.txt").text;
  const retained=JSON.parse(aggregate.match(/def retainedRoots : List \(List Nat\) := (\[[^\n]*\])/)[1]);
  ck("aggregate.retained45exact",eq(retained,old.filter(r=>r.phase===65).map(r=>r.prefix)));
  ck("aggregate.unchanged_checked_append",aggregate.includes("simp only [representatives,List.all_append,Positive00.checked,Positive01.checked,Positive02.checked,Bool.true_and]"));
  ck("aggregate.no_full_cap_claim",aggregate.includes("∃ x : Nat, x≤18 ∧ HasContinuation (q++[x])"));
  components.push({path:"comparison/selected45-source-bindings.json",value:{schema:"p196-terminal5-full-selected-source-bindings-v1",records:literalRecords,source_comparisons:sourceComparisons,complete_declarations:ownDeclarations,source_or_kernel_invocations:0}});
  const proc=arg.custody.PROCESS,stdout=arg.custody.STDOUT,summary=arg.custody.SUMMARY,lock=arg.custody.INVOCATION_LOCK;
  ck("custody.input_auth",eq(arg.custody.INPUT_AUTHENTICATION,d.inputs));
  ck("custody.actual_source",proc.source.git_blob==="d092a8abff2ad15092403d36d040a3b947a14fdd"&&eq(lock.source,proc.source));
  ck("custody.process",proc.returncode===0&&proc.termination===null&&proc.error===null&&proc.launch_attempts===1&&proc.child_process_started===true);
  ck("custody.host_bounds",proc.elapsed_seconds>0&&proc.elapsed_seconds<30&&proc.wall_limit_seconds===30&&proc.address_space_limit_bytes===1073741824);
  ck("custody.raw_pin",eq(proc.result,arg.expectedRaw)&&eq(stdout.result,arg.expectedRaw));
  ck("custody.stdout_counts",eq(stdout.counts,d.counts)&&eq(stdout.stats,d.stats));
  ck("custody.inner_bounds",stdout.final_observed_seconds<20&&d.elapsed_seconds<=stdout.final_observed_seconds&&eq(lock.limits,d.limits)&&d.limits.result_bytes===67108864);
  ck("custody.complete_status",summary.status===d.status&&summary.unknown===0&&summary.all_45_old_positive_roots_still_have_extension===true);
  ck("custody.summary_phase_counts",eq(summary.phase_live_counts,phaseRecords.map(r=>r.live)));
  ck("custody.summary_counts",eq(summary.counts,d.counts)&&eq(summary.stats,d.stats)&&summary.old_root_exclusions===0);
  return {checks,components,complete_declarations:ownDeclarations,source_comparisons:sourceComparisons,prints,counts:{states,obligations,oldReject,oldNegative,completeEdges,roots:855,positive:338,negative:517,unknown:0,shorter_roots:45,old_root_exclusions:0,witnesses:338,selected_witnesses:45,selected_rows:675,selected_edges:630,source_modules:6,complete_declarations:ownDeclarations.length,prints:prints.length},phase_records:phaseRecords,domains,qualification:"Stored graph, joins, labels, custody and full finite source consistency only. No norm/partialEdgeB predicate, model, search, serializer, compiler or native proof was invoked. The source-only witness packet proves the45-root non-exclusion claim after native verification; complete338/517 classification remains computational."};
}

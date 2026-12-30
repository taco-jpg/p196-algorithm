function adaptHighThreeCoverBodies(sources, measuredRepair, identify) {
  "use strict";
  const checks = [];
  function check(name, pass, detail = null) {
    checks.push({name, pass: Boolean(pass), detail});
    if (!pass) throw new Error(name);
  }
  function tokens(line) {
    const out = [];
    let start = -1, depth = 0;
    for (let i = 0; i <= line.length; i++) {
      const c = line[i] || " ";
      if (start < 0) { if (/\s/.test(c)) continue; start = i; }
      if (c === "(" || c === "[") depth++;
      if (c === ")" || c === "]") depth--;
      if (depth < 0) throw new Error("unbalanced application");
      if (depth === 0 && /\s/.test(c)) {
        out.push(line.slice(start, i)); start = -1;
      }
    }
    if (depth !== 0 || start >= 0) throw new Error("unbalanced token tail");
    return out;
  }
  function theoremRecords(text) {
    return Array.from(text.matchAll(/^theorem ([^\s]+)[\s\S]*?(?=^#print axioms)/gm),
      m => ({name:m[1], offset:m.index, text:m[0],
        header:m[0].slice(0,m[0].indexOf(":= by")+5),
        body:m[0].slice(m[0].indexOf(":= by")+5)}));
  }
  const measuredPath = "source/P196/UniformCapLeftTailDynamics/RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty01Part01.lean";
  const history = "/-! Native736 preventive proof-body adaptation: fixed typed child proofs,\nexplicit equality transport and complete cover applications replace dependent\nrfl substitutions. No failure is claimed for these unattempted declarations.\nAll theorem statements, definitions, finite facts, imports, audits and limits remain literal. -/\n";
  const records = [];
  for (const [path, before] of Object.entries(sources)) {
    if (path === measuredPath) {
      check("measured_original_identity", identify(before).git_blob === "463decefe86a3ef78fba22692e561e92e737ea76");
      check("measured_successor_identity", identify(measuredRepair).git_blob === "9430e40d12a1d2861a9428561c5124f19ac449e2");
      records.push({path, mode:"MEASURED_SEPARATELY_SEALED", before:identify(before), after:identify(measuredRepair), text:measuredRepair,
        measured_inverse:"4496cd7b3a56b21cc3c6e819cd859778d6e1fa4b", spans:[], branch_routes:[]});
      continue;
    }
    const spans = [], routes = [];
    for (const d of theoremRecords(before)) {
      if (!d.body.includes("rcases hedge with rfl")) continue;
      const m = d.body.match(/^\n  refine prefix_cons_cover_of_edges ([^\n]+)\n    ([^\n]+) \?_\n  intro edge hedge\n  simp only \[List\.mem_cons,List\.not_mem_nil,or_false\] at hedge\n  rcases hedge with (rfl(?: \| rfl)*)\n([\s\S]*?)\n*$/);
      check("exact_old_shape:"+d.name, !!m);
      const a=tokens(m[1]), b=tokens(m[2]);
      check("application_arity:"+d.name,a.length===8&&b.length===3);
      const [y,ys,seed,l,i,r,s,p]=a, [edgeList,predicate,cell]=b;
      check("cell_name:"+d.name,/^hi3_step_\d+$/.test(cell));
      const edges=Array.from(edgeList.matchAll(/\(\d+,\d+,\d+\)/g),x=>x[0]);
      check("literal_edges:"+d.name,"["+edges.join(",")+"]"===edgeList);
      const arity=m[3].split(" | ").length;
      check("branch_count:"+d.name,edges.length===arity&&(arity===1||arity===2));
      let branches;
      if (arity===1) branches=[m[4].replace(/^  /gm,"")];
      else {
        check("two_branch_markers:"+d.name,m[4].startsWith("  · "));
        branches=m[4].slice(4).split(/\n  · /).map(t=>t.replace(/^  /gm,""));
      }
      check("exact_branch_terms:"+d.name,branches.length===arity&&branches.every(t=>/^exact /.test(t)&&!/\b(edge|hedge)\b/.test(t)));
      const childType=edge=>"PrefixTransitionCover "+ys+" "+seed+" "+l+" "+i+" "+predicate+" "+edge;
      let body="\n";
      branches.forEach((term,j)=>{
        body+="  have hChild"+j+" : "+childType(edges[j])+" := by\n";
        body+=term.split("\n").map(line=>"    "+line).join("\n")+"\n";
      });
      body+="  have hChildren : ∀ edge : PrefixTransition, edge∈"+edgeList+" →\n";
      body+="      "+childType("edge")+" := by\n";
      body+="    intro edge hedge\n";
      body+="    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge\n";
      body+="    rcases hedge with "+edges.map((_,j)=>"hEdge"+j).join(" | ")+"\n";
      edges.forEach((_,j)=>{
        const bullet=arity===1?"    ":"    · ";
        const continuation=arity===1?"      ":"        ";
        body+=bullet+"exact Eq.mpr\n";
        body+=continuation+"(congrArg (fun e : PrefixTransition =>\n";
        body+=continuation+"  "+childType("e")+") hEdge"+j+") hChild"+j+"\n";
      });
      body+="  exact prefix_cons_cover_of_edges "+m[1]+"\n";
      body+="    "+m[2]+" hChildren\n\n";
      const newText=d.header+body;
      spans.push({theorem:d.name,old_offset:d.offset,old_text:d.text,new_text:newText});
      routes.push({theorem:d.name,application_arguments:a,edges,predicate,cell,
        exact_old_branch_terms:branches,transport:"Eq.mpr (congrArg samePredicate hEdge) fixedChild"});
    }
    let after=before;
    for (const span of spans.slice().reverse()) {
      check("forward_span:"+span.theorem,after.slice(span.old_offset,span.old_offset+span.old_text.length)===span.old_text);
      after=after.slice(0,span.old_offset)+span.new_text+after.slice(span.old_offset+span.old_text.length);
    }
    if (spans.length) {
      const anchor="namespace UniformCapLeftTailDynamics\n";
      check("unique_namespace_anchor:"+path,after.split(anchor).length===2);
      after=after.replace(anchor,history+anchor);
      spans.push({kind:"preventive_history_comment",old_text:anchor,new_text:history+anchor});
    }
    let recovered=after;
    for(const span of spans.slice().reverse()){
      check("unique_inverse_span:"+(span.theorem||path),recovered.split(span.new_text).length===2);
      recovered=recovered.replace(span.new_text,span.old_text);
    }
    check("whole_inverse:"+path,recovered===before);
    const oldDs=theoremRecords(before),newDs=theoremRecords(after);
    check("declaration_count:"+path,oldDs.length===newDs.length);
    oldDs.forEach((d,j)=>{
      check("header:"+d.name,d.header===newDs[j].header);
      check("untouched_body:"+d.name,routes.some(x=>x.theorem===d.name)||d.body===newDs[j].body);
    });
    for(const [label,re] of [["imports",/^import .+$/gm],["audits",/^#print axioms .+$/gm],["options",/^set_option .+$/gm]]){
      check(label+":"+path,JSON.stringify(before.match(re)||[])===JSON.stringify(after.match(re)||[]));
    }
    check("rfl_sites_removed:"+path,!/rcases hedge with rfl/.test(after));
    records.push({path,mode:spans.length?"PREVENTIVE_UNATTEMPTED":"UNCHANGED_NO_MATCHING_SITE",
      before:identify(before),after:identify(after),text:after,spans,branch_routes:routes});
  }
  check("same119paths",records.length===119);
  return {schema:"p196-high-three-typed-child-preventive-adaptation/v1",records,checks,
    scope:"Pure text transformation only; no Lean, inverse, checker, finite predicate or old generator invocation."};
}

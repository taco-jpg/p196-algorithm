function checkEighthActualPacket(api, parent, pure, registry, overlay, inverse, H) {
  const records=[], failures=[];
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const check=(id,ok,detail)=>{const r={id,ok:!!ok};if(!ok){r.detail=detail;failures.push(r);}records.push(r);};
  const pin=(id,text,p)=>{const q=H.textPin(text);for(const k of ["git_blob","bytes","sha256"])check(id+"."+k,q[k]===p[k],{computed:q[k],expected:p[k]});};
  const samePin=(a,b)=>a&&b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
  const imports=s=>[...s.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]);
  const whole=new Map(api.whole_sources.map(s=>[s.module,s]));
  const nodes=new Map(api.current_boundary.nodes.map(s=>[s.module,s]));
  const accepted=new Map(registry.map(s=>[s.module,s]));
  const all=[...api.own_declarations,...api.retained_defining_contracts];
  const get=(m,n)=>all.find(d=>d.module===m&&d.name===n);
  const actual=api.subjects.find(s=>s.role==="ACTUAL"), algebra=api.subjects.find(s=>s.role==="PURE");
  check("subjects.count",api.subjects.length===2);
  check("subjects.actual.pin",actual.source.git_blob==="51869b49f9ff9ec2765bb81f38d6ed926093d432");
  check("subjects.pure.pin",algebra.source.git_blob==="9fb947361ef6266fe771d9e03d309ff4df2216e3");
  check("whole.unique",whole.size===api.whole_sources.length);
  check("graph.unique",nodes.size===api.current_boundary.nodes.length);
  check("registry.count",registry.length===1093);
  for(const s of api.whole_sources){
    pin("whole."+s.module,s.full_source,s.source);
    check("whole.imports."+s.module,eq(imports(s.full_source),s.imports));
    check("whole.graph."+s.module,samePin(nodes.get(s.module)?.source,s.source));
    check("whole.graph.imports."+s.module,eq(nodes.get(s.module)?.imports,s.imports));
  }
  for(const [catalog,rows] of [["own",api.own_declarations],["retained",api.retained_defining_contracts],["direct",api.direct_defining_contracts]]){
    const keys=new Set();
    for(const d of rows){
      const id=catalog+"."+d.module+"."+d.name+"@"+d.source_start_utf16;
      const s=whole.get(d.module), key=d.module+"::"+d.name+"::"+d.source_start_utf16;
      check(id+".unique",!keys.has(key));keys.add(key);
      check(id+".source",samePin(s?.source,d.source));
      check(id+".extent",!!s&&s.full_source.slice(d.source_start_utf16,d.source_start_utf16+d.full_declaration.length)===d.full_declaration);
      pin(id+".declaration",d.full_declaration,d.declaration_identity);
      check(id+".type_prefix",typeof d.full_type==="string"&&d.full_declaration.startsWith(d.full_type));
      if(d.kind==="theorem"){
        const delim=d.full_declaration.indexOf(":= by");
        if(delim>=0)check(id+".complete_proof_header",d.full_type.trim()===d.full_declaration.slice(0,delim).trim());
      }
    }
  }
  for(const d of pure.own_declarations){
    const cur=api.own_declarations.find(x=>x.module===d.module&&x.name===d.name);
    check("pure.literal."+d.name,eq(cur,d));
  }
  for(const s of api.subjects){
    pin("subject."+s.module,s.full_source,s.source);
    check("subject.whole."+s.module,s.full_source===whole.get(s.module)?.full_source);
    check("subject.imports."+s.module,eq(imports(s.full_source),s.imports));
    check("subject.options."+s.module,eq(s.full_source.split("\n").filter(l=>l.startsWith("set_option ")),s.options));
    const names=[...s.full_source.matchAll(/^#print axioms ([^\n]+)$/gm)].map(m=>m[1].trim());
    check("subject.audit_count."+s.module,names.length===s.ordered_audits.length);
    for(let i=0;i<names.length;i++){
      const a=s.ordered_audits[i],d=get(s.module,a.name);
      check("audit."+s.module+"."+i+".source",a.command==="#print axioms "+names[i]);
      check("audit."+s.module+"."+i+".public",!!d&&d.visibility==="public");
      check("audit."+s.module+"."+i+".label",a.expected_output_name===d?.qualified_name);
      check("audit."+s.module+"."+i+".unique",names.indexOf(names[i])===i);
    }
    check("subject.no_admission."+s.module,!/\b(?:sorry|admit|axiom)\b/.test(s.full_source.replace(/^#print axioms.*$/gm,"")));
    check("subject.no_eval."+s.module,!/#eval|native_decide|run_tac/.test(s.full_source));
  }
  check("audit.total",api.subjects.reduce((n,s)=>n+s.ordered_audits.length,0)===25);
  check("own.count",api.own_declarations.length===80);
  check("own.anonymous",api.own_declarations.filter(d=>d.kind==="instance").length===5);
  const actualNames=api.own_declarations.filter(d=>d.module===actual.module);
  check("actual.named.count",actualNames.length===20);
  const edges=api.current_boundary.nodes.flatMap(n=>n.imports.map(to=>({from:n.module,to,kind:to.startsWith("P196.")?"project":"sdk"})));
  check("graph.exact_edges",eq(edges,api.current_boundary.edges)||eq(edges.map(e=>JSON.stringify(e)).sort(),api.current_boundary.edges.map(e=>JSON.stringify(e)).sort()));
  const order=api.current_boundary.topological_modules, pos=new Map(order.map((m,i)=>[m,i]));
  check("graph.topological.count",order.length===nodes.size);
  const statusCounts={};
  for(const n of nodes.values()){
    statusCounts[n.status]=(statusCounts[n.status]||0)+1;
    for(const m of n.imports){
      check("graph.edge."+n.module+"->"+m+".present",nodes.has(m)||["Std","Lean"].includes(m));
      if(nodes.has(m))check("graph.edge."+n.module+"->"+m+".topological",pos.get(m)<pos.get(n.module));
    }
    if(n.status==="ACCEPTED1093_RESTORE_ONLY"){
      const a=accepted.get(n.module);
      check("accepted."+n.module+".source",samePin(a?.source,n.source));
      check("accepted."+n.module+".imports",eq(a?.imports,n.imports));
      check("accepted."+n.module+".object",eq(a?.object,n.accepted_object));
    } else check("pending."+n.module+".whole",whole.has(n.module));
  }
  check("graph.status_counts",eq(Object.entries(statusCounts).sort(),Object.entries(api.current_boundary.status_counts).sort()));
  check("graph.node_count",nodes.size===607);
  check("graph.project_edges",edges.filter(e=>e.kind==="project").length===1271);
  check("graph.sdk_edges",edges.filter(e=>e.kind==="sdk").length===31);
  const reached=new Set();function visit(m){if(reached.has(m)||!nodes.has(m))return;reached.add(m);for(const x of nodes.get(m).imports)visit(x);}
  visit(actual.module);check("graph.all_reached",reached.size===nodes.size);
  for(const sub of overlay.source_substitutions){
    const w=whole.get(sub.module),n=nodes.get(sub.module);
    check("substitution."+sub.module+".old",parent.whole_sources.find(s=>s.module===sub.module)?.source.git_blob===sub.historical_source.git_blob);
    check("substitution."+sub.module+".current",samePin(w?.source,sub.current_source)&&samePin(n?.source,sub.current_source));
    check("substitution."+sub.module+".body",w?.full_source===sub.full_after);
    pin("substitution."+sub.module+".complete",sub.full_after,sub.current_source);
    check("substitution."+sub.module+".peer",n?.authority?.git_blob===sub.independent_peer.git_blob);
  }
  for(const row of overlay.selected_dependency_rows){
    const n=nodes.get(row.module);
    check("original66."+row.index+".module",!!n);
    if(row.reported_status==="UNINVOKED")check("original66."+row.index+".disposition",n.status==="ORIGINAL66_EXPLICIT_UNINVOKED");
    else if(row.reported_status==="PASS")check("original66."+row.index+".adopted",n.status==="ACCEPTED1093_RESTORE_ONLY");
    else check("original66."+row.index+".fresh_revision",n.status==="FRESH_MEASURED_REPAIR_UNINVOKED_ROOT_PEER_CLOSED"&&n.source.git_blob===row.replacement.git_blob);
  }
  for(const b of api.direct_private_helper_bindings){
    const bs=whole.get(b.binding_module),ts=whole.get(b.target_module);
    check("private."+b.alias+".binding",bs?.full_source.includes(b.full_binding));
    check("private."+b.alias+".binding_pin",samePin(bs?.source,b.binding_source));
    check("private."+b.alias+".target_pin",samePin(ts?.source,b.target_source));
    check("private."+b.alias+".target_type",ts?.full_source.includes(b.target_declaration.full_declaration));
    check("private."+b.alias+".local",actual.full_source.includes(b.local_declaration.full_declaration));
    check("private."+b.alias+".target_module_name",b.full_binding.includes(String.fromCharCode(96)+b.target_module));
    check("private."+b.alias+".target_decl_name",b.full_binding.includes(String.fromCharCode(96)+b.target_qualified_name));
    for(const [tag,path] of [["binding",b.import_route],["target",b.target_import_route]]){
      check("private."+b.alias+"."+tag+".start",path[0]===actual.module);
      for(let i=1;i<path.length;i++)check("private."+b.alias+"."+tag+"."+i,nodes.get(path[i-1])?.imports.includes(path[i]));
    }
  }
  for(const b of api.public_alias_bindings){
    check("public_alias."+b.local_declaration.name+".local",actual.full_source.includes(b.local_declaration.full_declaration));
    check("public_alias."+b.local_declaration.name+".target",whole.get(b.target_declaration.module)?.full_source.includes(b.target_declaration.full_declaration));
    for(let i=1;i<b.import_route.length;i++)check("public_alias."+b.local_declaration.name+".edge"+i,nodes.get(b.import_route[i-1])?.imports.includes(b.import_route[i]));
  }
  const d=n=>get(actual.module,n).full_declaration;
  const tuple=parent.original_caller.ordered_witnesses;
  check("caller.witness_count",tuple.length===105&&api.original_caller.retained_witness_count===105);
  check("caller.ordered_metadata",eq(tuple,api.original_caller.ordered_witnesses));
  const oldStructure=get(parent.subjects[1].module,"OriginalProfile");
  check("caller.exact_original_header",get(actual.module,"OriginalProfile").full_type===oldStructure.full_type);
  check("caller.prior105",d("OriginalProfile").includes("prior : Terminal5TenEightSeventhRefined.OriginalProfile width rows base "+tuple.join(" ")));
  const profileName="caps_phase57_five_seventeen_four69two_seventh69_six_seven_eight_high_eighth_refined_values_profile";
  check("caller.obtain105",d(profileName).includes("obtain ⟨"+tuple.join(",")+",old⟩"));
  check("caller.return105",d(profileName).includes("exact ⟨"+tuple.join(",")+",profile⟩"));
  check("caller.pass105",d(profileName).includes("profile_original width rows hc base hb hw8 "+tuple.join(" ")+" old"));
  check("caller.same_prior",d("profile_original").includes("refine { prior := old, width_eight := hw8"));
  check("caller.same_old_columns",d("profile_original").includes("old.refined_columns six seven eight height75 nine"));
  check("caller.wrapped_base",d("profile_original").includes("(nextBase_allowed base hb) hw8"));
  check("caller.generic_width",get(actual.module,profileName).full_type.includes("(hw8 : 8≤width)"));
  check("caller.construction_width23",d("construction_eighth_refined_profiles").includes("obtain ⟨width,rows,hw23,hc⟩ := construction"));
  check("caller.construction_width8",d("construction_eighth_refined_profiles").includes("have hw8 : 8≤width := Nat.le_trans (by decide) hw23"));
  check("caller.construction_same_cap",d("construction_eighth_refined_profiles").includes("width rows hc base hb hw8 hfive hseventeen hfifth hone htwo"));
  check("caller.construction_supplier",get("P196.W20ScalarT240.Spec","Construction").full_declaration.includes("23 ≤ width"));
  check("coefficient.same_seventh",d("profile_columns").includes("old.prior.prior.deep.source"));
  check("coefficient.extend_actual",d("profile_columns").includes("actual_extend width rows hc base hb 5 7 (by decide) hw8"));
  check("coefficient.r_getD7",d("profile_columns").includes("let r : Fin 19 := ⟨(Q rows base 5).getD 7 0,Nat.lt_succ_of_le ext8.2⟩"));
  check("coefficient.same_old_profile",d("profile_columns").includes("{ prior := old, columns := tr, gates := gates, selected := selected }"));
  check("coefficient.same_old_future",d("profile_columns").includes("tr old.prior.prior.prior_values"));
  const N=Array.from({length:20},(_,i)=>"N"+(i+5));
  check("cuts.twenty_existentials",get(actual.module,"profile_transport").full_type.includes("∃ "+N.join(" ")+" : Fin 2"));
  check("cuts.r_and_twenty_only",get(actual.module,"profile_columns").full_type.includes("∃ r : Fin 19, ∃ "+N.join(" ")+" : Fin 2"));
  check("cuts.old38retained",api.original_caller.retained_all_conditional_cuts.length===38);
  for(let p=5;p<=24;p++){
    const k=8-Math.floor((p-5)/4), n=8-Math.floor((p-4)/4);
    check("cut."+p+".binding",d("TransportProfile").includes("cut"+p+" : N"+p+".val=H rows base "+p+" "+k));
    check("cut."+p+".forward_field",d("TransportProfile").includes("forward"+p+" : (Q rows base "+(p+1)+").take "+n+"="));
    check("cut."+p+".actual_request",d("profile_transport").includes("width rows hc base hb "+p+" "+k+" "+n+" (by decide) (by decide) hw"+k+" (by decide)"));
    check("cut."+p+".separate_obtain",d("profile_transport").includes("obtain ⟨N"+p+",cut"+p+",out"+p+",q"+(p+1)+"⟩ := forward_model"));
    check("cut."+p+".stored",d("profile_transport").includes("cut"+p+" := cut"+p+", forward"+p+" := out"+p+", q"+(p+1)+" := q"+(p+1)));
    check("cut."+p+".depth_metadata",api.physical_columns.new_cuts[p-5].depth===k);
    check("cut."+p+".crop_metadata",api.physical_columns.crops[p-5].target_depth===n);
  }
  check("transport.call_count",(d("profile_transport").match(/:= forward_model/g)||[]).length===20);
  check("transport.forward_cap",d("forward_model").includes("ActualPrefixForward.caps_forward_prefix"));
  check("transport.length_proof",d("forward_model").includes("rw [step_length,len]"));
  check("transport.no_old_cut_identification",!d("profile_transport").includes("Fin.ext"));
  for(const [p,k,n] of [[6,8,4],[7,8,4],[8,8,4],[9,7,3],[10,7,3],[11,7,3],[12,7,3],[13,6,2],[14,6,2],[15,6,2],[16,6,2],[17,5,1],[18,5,1],[19,5,3],[20,5,3],[21,4,2],[22,4,2],[23,4,2],[24,4,2],[25,3,3]])
    check("gate.crop."+p,d("profile_gates").includes("crop_model _ _ "+k+" "+n+" (by decide) tr.q"+p));
  check("gate11.same_value",d("profile_gates").includes("take_value _ _ 7 3 (by decide) tr.q11"));
  for(const name of ["Terminal11SixFourth.caps_phase11_six_fourth_bound","Terminal17Backward.caps_phase19_common_future","Terminal21RigidFuture.caps_phase21_to24_rigid","Terminal25WidthBoundary.caps_phase25_third_prefix","Terminal25TwoValues.caps_phase25_two_values"])
    check("gate.accepted."+name,d("profile_gates").includes(name+" width rows hc base hb"));
  check("gate25.actual_value",d("profile_gates").includes("(Q rows base 25).getD 2 0=10 ∨"));
  check("gate25.actual_prefix",d("profile_gates").includes("(Q rows base 25).take 3=[8,12,(Q rows base 25).getD 2 0]"));
  for(const name of ["six_one_refined_values","six_six_refined_values","seven_one_refined_values","seven_five_refined_values"])
    check("contraction."+name,d("profile_values").includes(name+" y z r "+N.join(" ")+" previous g5 g9 g13 g17 g21"));
  const allowed=[[4,9,13,14,18],[3,4,8],[0,2,3,5,7,8],[10,12,13,15,17,18]];
  for(const xs of allowed)check("cover."+xs.join("_"),d("RefinedValues").includes("y∈["+xs.join(",")+"]"));
  check("cover.twenty",allowed.reduce((n,x)=>n+x.length,0)===20);
  check("cover.retained29",api.results.previous_candidates===29);
  const valuesName="caps_phase57_five_seventeen_four69two_seventh69_six_seven_eight_high_eighth_refined_values";
  const oldValues=get(parent.subjects[1].module,"caps_phase57_five_seventeen_four69two_seventh69_six_seven_eight_high_seventh_refined_values");
  for(const tail of ["selected six seven eight height75 nine","fifth","fifth_four_excluded six seven eight height75 nine","seven_two_excluded six seven eight height75 nine","four_pairs six seven eight height75 nine","sixth_values six seven eight height75 nine"]){
    const esc=tail.replace(/[.*+?^$()|[\]{}\\]/g,"\\$&");
    const re=new RegExp("profile((?:\\.prior)+)\\."+esc);
    const old=oldValues.full_declaration.match(re),cur=d(valuesName).match(re);
    check("prior_depth."+tail,!!old&&!!cur&&cur[1]===old[1]+".prior");
  }
  check("new_value.old_refined",d(valuesName).includes("profile.prior.refined_values six seven eight height75 nine"));
  check("new_value.current",d(valuesName).includes("profile.eighth_values six seven eight height75 nine"));
  check("inverse.addition",inverse.prior_content===null&&inverse.after_text===actual.full_source);
  pin("inverse.full",inverse.after_text,inverse.after_source);
  for(const p of inverse.preserved_partials)pin("inverse.partial."+p.label,p.text,p.pin);
  for(let i=0;i<inverse.exact_extensions.length;i++){
    const e=inverse.exact_extensions[i],p=inverse.preserved_partials.find(p=>samePin(p.pin,e.before)),op=e.operation;
    check("inverse."+i+".before",!!p);
    check("inverse."+i+".old_slice",p.text.slice(op.offset_utf16,op.offset_utf16+op.old_text.length)===op.old_text);
    const after=p.text.slice(0,op.offset_utf16)+op.new_text+p.text.slice(op.offset_utf16+op.old_text.length);
    check("inverse."+i+".forward",after===actual.full_source);
    const rev=op.inverse;
    check("inverse."+i+".new_slice",after.slice(rev.offset_utf16,rev.offset_utf16+rev.old_text.length)===rev.old_text);
    check("inverse."+i+".reverse",after.slice(0,rev.offset_utf16)+rev.new_text+after.slice(rev.offset_utf16+rev.old_text.length)===p.text);
  }
  check("execution.zero",Object.values(api.execution).every(x=>x===0));
  return {schema:"P196_EIGHTH_ACTUAL_AUTHOR_STATIC_CHECKS_V1",status:failures.length?"FINDINGS":"PASS_STATIC_ONLY",counts:{checks:records.length,passed:records.length-failures.length,failures:failures.length},failures,records,execution:{lean:0,source:0,certificate:0,provider:0,controller:0,numerical_research:0},qualification:"Static text, source identity, API, graph, caller and physical-depth checks only. Actual author checks are not an independent Actual peer or Lean acceptance."};
}

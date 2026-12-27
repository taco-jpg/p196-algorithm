function verifyMask24IncomingCutRefinement(input) {
  const U = Function(input.utility_source)();
  const id = raw => U.rawIdentity(U.utf8Encode(raw, U.LIMITS.logical_record_bytes));
  const canonical = v => v === null || typeof v !== "object" ? JSON.stringify(v) :
    Array.isArray(v) ? "[" + v.map(canonical).join(",") + "]" :
      "{" + Object.keys(v).sort().map(k => JSON.stringify(k)+":"+canonical(v[k])).join(",") + "}";
  const equal = (a,b) => canonical(a) === canonical(b);
  const checks = [];
  function ck(name, pass, detail) {
    checks.push({name, pass:!!pass, ...(detail === undefined ? {} : {detail})});
  }
  function count(raw, needle) { return raw.split(needle).length-1; }
  function decomment(raw) {
    let out="", depth=0, i=0;
    while (i<raw.length) {
      if (raw.slice(i,i+2)==="/-") {depth++;out+="  ";i+=2;continue;}
      if (depth && raw.slice(i,i+2)==="-/") {depth--;out+="  ";i+=2;continue;}
      if (!depth && raw.slice(i,i+2)==="--") {
        while(i<raw.length && raw[i]!=="\n"){out+=" ";i++;}
        continue;
      }
      out += depth ? (raw[i]==="\n" ? "\n" : " ") : raw[i];
      i++;
    }
    return {text:out, depth};
  }
  function parameterNames(header) {
    const stop=header.indexOf(" :\n");
    if(stop<0)throw Error("missing public result delimiter");
    const before=header.slice(0,stop);
    const names=[];
    let depth=0,start=-1;
    for(let i=0;i<before.length;i++){
      if(before[i]==="("){if(depth===0)start=i+1;depth++;}
      else if(before[i]===")"){
        depth--;
        if(depth===0){
          const term=before.slice(start,i),colon=term.indexOf(":");
          if(colon<0)throw Error("untyped public binder");
          names.push(...term.slice(0,colon).trim().split(/\s+/));
        }
      }
    }
    return {names,balanced:depth===0};
  }
  const E=input.evidence, F=Object.fromEntries(input.files.map(f=>[f.role,f]));
  for(const [key,record] of Object.entries(E)){
    ck("evidence.identity."+key,equal(id(record.raw),record.identity));
    ck("evidence.complete."+key,record.raw.length>0);
  }
  ck("evidence.fixed.parent",E.parent_source.identity.computed_git_blob==="3253404413adc5c599bfe6c6ef9eee2092a4f5cb");
  ck("evidence.fixed.foundation",E.foundation_source.identity.computed_git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
  ck("evidence.fixed.graph",E.saved_graph.identity.computed_git_blob==="fcbbd2d5a8183bcdd2a1ff07a1dc82cfa5e701f9");
  ck("evidence.fixed.parent-peer",E.parent_peer.identity.computed_git_blob==="a736c7021a2d34eed154c41aa0c9dc2da9ae662a");
  ck("files.count",input.files.length===8);
  ck("files.unique",new Set(input.files.map(f=>f.path)).size===8);
  for(const f of input.files){
    ck("file.identity."+f.role,equal(id(f.raw),f.identity));
    ck("file.terminal-newline."+f.role,f.raw.endsWith("\n") && (["derivation","notes"].includes(f.role) || !f.raw.endsWith("\n\n")));
  }
  const s=F.source.raw, a=F.audit.raw;
  const api=JSON.parse(F.api.raw), types=JSON.parse(F.types.raw), closure=JSON.parse(F.closure.raw);
  const extract=JSON.parse(F.extract.raw), parent=JSON.parse(E.parent_index.raw);
  const peer=JSON.parse(E.parent_peer.raw);
  const oldClosure=JSON.parse(E.parent_closure.raw);
  ck("selected.source",equal(F.source.identity,input.expected.source));
  ck("selected.audit",equal(F.audit.identity,input.expected.audit));
  ck("api.source",equal(api.target.source,F.source.identity));
  ck("api.audit",equal(api.target.audit,F.audit.identity));
  ck("api.full-scope",equal(api.scope,{new_modules:1,endpoints:1,full_arguments:25,physical_edges:3,project_nodes:3,project_edges:2}));
  ck("api.target-prefix",equal(api.target_prefix,[10,4,6,6,13,16,8]));
  ck("api.width",api.caller_width==="8≤T" && equal(api.derived_widths,["7≤Q","6≤P","5≤X"]));
  ck("api.full-edges",equal(api.full_edges,[{from:"x",to:"p",width:"hXP",join:"hxp"},{from:"p",to:"q",width:"hPQ",join:"hpq"},{from:"q",to:"t",width:"hQT",join:"hqt"}]));
  ck("api.native-null",api.native===null&&api.accepted_object===null&&api.runtime===null&&api.base_commit===null);
  ck("api.no-unwarranted-conclusions",Object.values(api.no_claims).every(x=>x===true));
  ck("api.parent-fixed",equal(api.parent.source,E.parent_source.identity)&&equal(api.parent.audit,E.parent_audit.identity)&&equal(api.parent.index,E.parent_index.identity));
  ck("api.parent-peer-fixed",equal(api.parent.peer,E.parent_peer.identity));
  ck("api.parent-specialization",equal(api.parent.fixed_parameters,{e:1,f:0})&&api.parent.theorem_calls===1);
  ck("parent.header-literal",count(E.parent_source.raw,parent.target.full_header+" := by")===1);
  ck("parent.audit-literal",count(E.parent_audit.raw,parent.target.full_header.replace("theorem ten_four_six_six_thirteen_incoming_profiles","example")+" := by")===1);
  ck("parent.peer-native-pending",peer.status==="PASS_SOURCE_ONLY"&&peer.native_acceptance===null);
  ck("parent.peer-selected-generic",JSON.stringify(peer.selected_generic_source).includes("3253404413adc5c599bfe6c6ef9eee2092a4f5cb"));
  const H=api.target.full_header, AH=H.replace("theorem mask_twenty_four_incoming_profile_with_cut_restriction","example");
  ck("header.source-complete",count(s,H+" := by")===1);
  ck("header.audit-complete",count(a,AH+" := by")===1);
  ck("header.metadata-complete",types.header===H&&types.full_imported_audit===a);
  const parsed=parameterNames(H);
  ck("header.argument-order",equal(parsed.names,input.expected.arguments));
  ck("header.full25",parsed.balanced&&parsed.names.length===25&&types.full_argument_count===25&&api.target.arity===25);
  ck("audit.complete-application",a.includes("exact "+api.target.endpoint+"\n    "+input.expected.arguments.join(" ")));
  ck("audit.one-example",(a.match(/^example\b/gm)||[]).length===1);
  ck("audit.print-endpoint",count(a,"#print axioms "+api.target.endpoint)===1);
  const ds=decomment(s),da=decomment(a);
  ck("source.comments-balanced",ds.depth===0);
  ck("audit.comments-balanced",da.depth===0);
  ck("source.no-proof-escape",!/\b(sorry|admit|native_decide|axiom|unsafe|partial)\b/.test(ds.text));
  ck("audit.no-proof-escape",!/\b(sorry|admit|native_decide|axiom|unsafe|partial)\b/.test(da.text));
  ck("source.one-public",(ds.text.match(/^theorem\b/gm)||[]).length===1);
  ck("source.five-private",(ds.text.match(/^private theorem\b/gm)||[]).length===5);
  ck("source.exact-direct-import",equal((ds.text.match(/^import .+$/gm)||[]),["import "+parent.target.module]));
  ck("source.no-new-axiom",!/^axiom\b/m.test(ds.text));
  ck("source.options-literal",equal(s.match(/^set_option .+$/gm),E.parent_source.raw.match(/^set_option .+$/gm)));
  ck("source.same-header-boundary",api.target.header_proof_delimiter===" := by"&&types.source_to_audit_transform.before===H&&types.source_to_audit_transform.after===AH);
  ck("source.exact-parent-call",count(s,parent.target.module.split(".").pop()+".ten_four_six_six_thirteen_incoming_profiles")===1);
  ck("source.exact-e1-f0",s.includes("q t Q T 1 0 hq hQT hqt hT (by decide) (by decide)"));
  ck("source.width-Q",s.includes("have hQ : 7 ≤ Q := by\n    have hWidth := hQT\n    unfold nextWidth at hWidth\n    split at hWidth <;> omega"));
  ck("source.width-P",s.includes("have hP : 6 ≤ P := by\n    have hWidth := hPQ\n    unfold nextWidth at hWidth\n    split at hWidth <;> omega"));
  ck("source.width-X",s.includes("have hX : 5 ≤ X := by\n    have hWidth := hXP\n    unfold nextWidth at hWidth\n    split at hWidth <;> omega"));
  ck("source.growing-first-head",s.includes("have hp0 : p 0 = 18 := by omega"));
  ck("source.growing-third-bit",s.includes("have haOne : a = 1 := by"));
  ck("source.growing-delay",s.includes("have hPair3 : p 3 = 9*carry p (P-3) ∧")&&s.includes("have hDelay : (p 3 + carry p (P-4)) % 10 ≤ 1 := by"));
  ck("source.growing-delayed-carry",s.includes("have hHi4 : carry p (P-4) = 1 := by omega"));
  ck("source.ng-forced-prefix",s.includes("p 0 = 4 ∧ p 1 = 17 ∧ p 2 = 4*a ∧\n      p 3 = 2+10*a ∧ p 4 = 18 := by"));
  ck("source.older-ng-fourth-cuts",s.includes("have hCell3 : x 3=5*a ∧ carry x 4=0 ∧ carry x (X-4)=1 := by"));
  ck("source.older-ng-final-equation",s.includes("folded_step x X 4 0 1 18 hx hNG (by omega) hLow4 hHigh4 h4"));
  ck("source.older-growing-head",s.includes("have hx0 : x 0 = 13 := by omega"));
  ck("source.older-growing-delay",s.includes("have hDelay : (13 + carry x (X-1)) % 10 ≤ 4 := by omega"));
  ck("source.only-b0-c1-discarded",s.includes("by_cases hbZero : b=0")&&s.includes("by_cases hcZero : c=0")&&s.includes("have hcOne : c=1 := by omega"));
  ck("source.actual-q-entries",s.includes("List.cons.inj hCoeffs")&&s.includes("have hq3Five : q 3=5 := by omega")&&s.includes("have hq4Seventeen : q 4=17 := by omega"));
  for(let i=0;i<5;i++){
    ck("source.full-pq-join-"+i,s.includes("(hpq "+i+" (by omega)).trans"));
    ck("source.full-xp-join-"+i,s.includes("(hxp "+i+" (by omega)).trans"));
  }
  ck("source.retains-q-width",s.includes("refine Or.inr ⟨hG, hWidth, a, b, c, d, z, r,"));
  ck("source.retains-high-and-low",s.includes("ha, hb, hc, hd, hz, hr, hHigh, ?_, hLow, hCorr.1, hCorr.2, hCB"));
  ck("source.actual-high-meaning",H.includes("[1,1,a,b,c,d,z,r]")&&H.includes("z ≤ d ∧ z ≤ r ∧ c ≤ b"));
  ck("source.no-target-assignment",!/\b(subst|generalize)\b/.test(ds.text));
  ck("source.numeric-index-normalization",(s.match(/simp only \[Nat\.reduceAdd\] at/g)||[]).length===15);
  ck("source.old-clock-left",H.includes("(carry q Q = 0 ∧ Q = T ∧"));
  ck("source.old-clock-right",H.includes("(carry q Q = 1 ∧ Q+1 = T ∧"));
  ck("result.ng-lists",equal(api.result.nongrowing,{clock:0,width:"Q=T",coefficients:[5,2,3,3,6,18,3],low:[0,0,0,0,0,0,1,0],high:[0,0,0,0,0,1,0,1]}));
  ck("result.growing-bits",equal(api.result.growing.witnesses,["a","b","c","d","z","r"])&&equal(api.result.growing.bounds,["a≤1","b≤1","c≤1","d≤1","z≤1","r≤1"]));
  ck("result.growing-correlation",equal(api.result.growing.preserved_correlations,["z≤d","z≤r"])&&api.result.growing.new_correlation==="c≤b");
  ck("result.actual-cut",api.result.growing.actual_cut_meaning==="carry q (Q-4) ≤ carry q (Q-3)");
  ck("closure.counts",closure.project_nodes===3&&closure.project_edges===2&&closure.nodes.length===3&&closure.edges.length===2);
  ck("closure.older-nodes-literal",equal(closure.nodes.slice(0,2),oldClosure.nodes));
  ck("closure.older-edges-literal",equal(closure.edges.slice(0,1),oldClosure.edges));
  ck("closure.new-node",closure.nodes[2].module===api.target.module&&closure.nodes[2].computed_git_blob===F.source.identity.computed_git_blob);
  ck("closure.new-edge",equal(closure.edges[1],{from:api.target.module,to:parent.target.module}));
  ck("closure.topological",equal(closure.topological_build_order,[...oldClosure.topological_build_order,api.target.module]));
  ck("closure.no-object-transfer",closure.parent19_native===null&&closure.current_native===null&&closure.object_transfer===null);
  for(const node of closure.nodes){
    const raw=node.module===api.target.module?s:node.module===parent.target.module?E.parent_source.raw:E.foundation_source.raw;
    const got=id(raw);
    ck("closure.identity."+node.module,node.bytes===got.bytes&&node.sha256===got.sha256&&node.computed_git_blob===got.computed_git_blob);
  }
  ck("inverse.whole-identity",equal(id(JSON.stringify(input.inverse,null,2)+"\n"),input.inverse_identity));
  ck("inverse.counts",equal(input.inverse.counts,{pairs:8,creation_stages:8,positions:8,literal_helper_copies:2,header_stages:1}));
  for(const pair of input.inverse.pairs){
    const file=input.files.find(f=>f.path===pair.path);
    ck("inverse.target."+file.role,file.raw===pair.after&&equal(file.identity,pair.after_identity));
    let value=pair.before,forward=true;
    for(const st of pair.stages){
      if(value.slice(st.offset,st.offset+st.find.length)!==st.find){forward=false;break;}
      value=value.slice(0,st.offset)+st.replace+value.slice(st.offset+st.find.length);
    }
    ck("inverse.forward."+file.role,forward&&value===pair.after);
    let back=pair.after,reverse=true;
    for(const st of pair.stages.slice().reverse()){
      if(back.slice(st.offset,st.offset+st.replace.length)!==st.replace){reverse=false;break;}
      back=back.slice(0,st.offset)+st.find+back.slice(st.offset+st.replace.length);
    }
    ck("inverse.reverse."+file.role,reverse&&back===pair.before&&pair.before===""&&equal(id(back),pair.before_identity));
  }
  for(const copy of input.inverse.literal_helper_copies){
    ck("copy.complete-equality."+copy.name,copy.before===copy.after&&equal(id(copy.before),copy.identity));
    ck("copy.donor."+copy.name,E.parent_source.raw.slice(copy.donor_offset,copy.donor_offset+copy.before.length)===copy.before&&equal(copy.donor,E.parent_source.identity));
    ck("copy.selected."+copy.name,s.slice(copy.selected_offset,copy.selected_offset+copy.after.length)===copy.after);
  }
  const ht=input.inverse.full_header_transform;
  const hs=ht.stages[0];
  ck("inverse.full-header-map",ht.before===H&&ht.after===AH&&hs.offset===0&&H.startsWith(hs.find)&&hs.replace+H.slice(hs.find.length)===AH);
  const graph=JSON.parse(E.saved_graph.raw);
  const root=graph.roots.find(r=>r.mask===24);
  const branches=graph.graph[root.key].growing.filter(k=>{const xs=k.split(",").map(Number);return xs[3]===5&&xs[4]===17;}).map(k=>({prefix:k,record:graph.graph[k],older_records:[...graph.graph[k].nongrowing,...graph.graph[k].growing].map(c=>({prefix:c,record:graph.graph[c]}))}));
  ck("graph.extract-root",equal(extract.root,root)&&equal(extract.root_record,graph.graph[root.key]));
  ck("graph.extract-identical-records",equal(extract.branches,branches));
  ck("graph.six-recorded-branches",branches.length===6);
  ck("graph.saved-older-empty",branches.every(b=>b.older_records.every(n=>n.record.nongrowing.length===0&&n.record.growing.length===0)));
  ck("graph.diagnostic-only",extract.status==="DIAGNOSTIC_ONLY_NOT_FORMAL_PROOF"&&input.expected.formal_graph_dependency===false);
  ck("graph.no-actual-occurrence",extract.actual196_occurrence===null&&extract.new_local_models===null);
  ck("notes.source-only",F.notes.raw.includes("Static checks concern exact source/data")&&F.notes.raw.includes("they do not execute Lean"));
  ck("derivation.no-first-clock-exclusion",F.derivation.raw.includes("Both first-edge clocks remain."));
  ck("derivation.actual-width",F.derivation.raw.includes("S\\ge22")&&F.derivation.raw.includes("T\\ge8"));
  ck("derivation.exact-discarded-profile",F.derivation.raw.includes("[9,14,1+9a,5,17]")&&F.derivation.raw.includes("[4,17,4a,2+10a,18]"));
  ck("derivation.no-new-actual-wrapper",F.derivation.raw.includes("No such wrapper is"));
  const failures=checks.filter(c=>!c.pass);
  return {
    schema:"p196-mask24-author-source-results-v1",
    status:failures.length?"FAIL_SOURCE_CHECK":"PASS_SOURCE_ONLY",
    check_count:checks.length,failed_count:failures.length,failures,checks,
    selected_source:F.source.identity,full_audit:F.audit.identity,
    scope:api.scope,qualification:"Static literal-source and saved-data checks, not Lean/native verification. No graph inversion algorithm was invoked.",
    native:null,object:null,runtime:null,base_commit:null
  };
}

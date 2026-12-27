(function verifyThreeSourceRepair(input, H, G, P) {
  const checks=[], findings=[];
  const canon=x=>JSON.stringify(H.canon(x));
  function check(id,ok,details){checks.push({id,pass:!!ok,details:details??null});if(!ok)throw Error("Static review failed: "+id);}
  function pinEq(a,b){return canon(a)===canon(b);}
  function sourceLines(s,re){return s.split("\n").filter(l=>re.test(l));}
  const bodies=input.bodies;
  function span(d,label){
    const source=bodies[d.source.git_blob];check(label+":source-present",!!source,d.source);
    check(label+":source-pin",pinEq(G.textPin(source),d.source));
    check(label+":complete-definition",source.slice(d.start_utf16,d.end_utf16)===d.definition,d.definition_pin);
    check(label+":complete-header",source.slice(d.start_utf16,d.type_end_utf16)===d.header,d.header_pin);
    check(label+":definition-pin",pinEq(G.textPin(d.definition),d.definition_pin));
    check(label+":header-pin",pinEq(G.textPin(d.header),d.header_pin));
  }
  let groups=0, publics=0, own=0, suppliers=0;
  for(let ti=0;ti<input.api.targets.length;ti++){
    const t=input.api.targets[ti],o=input.old_sources[ti],s=input.current_sources[ti],inv=input.inverses[ti],prefix="target:"+ti;
    check(prefix+":baseline-pin",pinEq(G.textPin(o),t.baseline_source));
    check(prefix+":current-pin",pinEq(G.textPin(s),t.source));
    check(prefix+":inverse-baseline",pinEq(inv.baseline,t.baseline_source));
    check(prefix+":inverse-current",pinEq(inv.current,t.source));
    const gs=[...inv.groups].sort((a,b)=>a.old_start_utf16-b.old_start_utf16);let pos=0,out="",delta=0;
    for(const g of gs){
      check(prefix+":group:"+g.id+":old",o.slice(g.old_start_utf16,g.old_start_utf16+g.old.length)===g.old);
      check(prefix+":group:"+g.id+":nonoverlap",g.old_start_utf16>=pos);
      out+=o.slice(pos,g.old_start_utf16)+g.new;pos=g.old_start_utf16+g.old.length;
      const at=g.old_start_utf16+delta;
      check(prefix+":group:"+g.id+":new",s.slice(at,at+g.new.length)===g.new);
      if(g.new_start_utf16!==undefined)check(prefix+":group:"+g.id+":new-coordinate",g.new_start_utf16===at);
      const stripped=g.new.split("\n").filter(l=>!/^\s*change /.test(l)).join("\n");
      check(prefix+":group:"+g.id+":bounded-shape",g.id==="record_layout"?g.old.replace(/\s+/g," ")===g.new.replace(/\s+/g," "):stripped===g.old);
      delta+=g.new.length-g.old.length;groups++;
    }
    out+=o.slice(pos);check(prefix+":entire-forward",out===s);
    let reverse=s,shift=0;
    for(const g of gs){const at=g.old_start_utf16+shift;reverse=reverse.slice(0,at)+g.old+reverse.slice(at+g.new.length);}
    check(prefix+":entire-reverse",reverse===o);
    const od=P.declarations(o),sd=P.declarations(s);
    check(prefix+":declaration-order",canon(od.map(x=>[x.name,x.kind,x.private]))===canon(sd.map(x=>[x.name,x.kind,x.private])));
    check(prefix+":declared-api",canon(sd)===canon(t.declarations));
    for(let j=0;j<sd.length;j++){
      check(prefix+":header:"+sd[j].name,sd[j].header===od[j].header,sd[j].header_pin);own++;
      if(!sd[j].private){check(prefix+":public-entire:"+sd[j].name,sd[j].definition===od[j].definition,sd[j].definition_pin);publics++;}
      if(sd[j].kind==="structure")check(prefix+":structure-entire:"+sd[j].name,sd[j].definition===od[j].definition);
    }
    for(const [tag,re]of [["imports",/^import /],["options",/^set_option /],["prints",/^#print /],["namespace",/^(namespace|end) /],["open",/^open /]]){
      check(prefix+":"+tag+"-exact",canon(sourceLines(o,re))===canon(sourceLines(s,re)));
    }
    const macros=x=>[...x.matchAll(/^macro\s+"[^"]+"\s*:\s*term\s*=>[\s\S]*?(?=\n\n|\n(?:private|theorem|end)\b)/gm)].map(m=>m[0]);
    check(prefix+":macros-entire",canon(macros(o))===canon(macros(s)));
    check(prefix+":public-api",canon(t.public_types)===canon(sd.filter(x=>!x.private)));
    check(prefix+":print-count",sourceLines(s,/^#print axioms /).length===t.public_endpoint_count);
    check(prefix+":unsafe-tokens-absent",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(P.mask(s).replace(/^#print axioms .*/gm,"")));
    for(let j=0;j<t.complete_supplier_declarations.length;j++){span(t.complete_supplier_declarations[j],prefix+":supplier:"+j);suppliers++;}
    for(let j=0;j<t.private_aliases.length;j++){
      const a=t.private_aliases[j];if(a.text!==undefined){
        check(prefix+":alias:"+j+":text",s.slice(a.start_utf16,a.end_utf16)===a.text);
        check(prefix+":alias:"+j+":pin",pinEq(G.textPin(a.text),a.text_pin));
        check(prefix+":alias:"+j+":historical-text",o.includes(a.text));
      }else check(prefix+":inherited-alias:"+j,!!a.inherited_unchanged);
      span(a.supplier,prefix+":alias:"+j+":supplier");
    }
    for(let j=0;j<t.inherited_aliases.length;j++)span(t.inherited_aliases[j].supplier,prefix+":inherited:"+j+":supplier");
    for(const f of t.supplier_source_files)check(prefix+":supplier-file:"+f.role,!!bodies[f.pin.git_blob]&&pinEq(G.textPin(bodies[f.pin.git_blob]),f.pin));
    check(prefix+":uncompiled",t.native_acceptance===false);
  }
  check("cohort:groups",groups===41,groups);check("cohort:own-declarations",own===36,own);check("cohort:public-declarations",publics===5,publics);check("cohort:supplier-occurrences",suppliers===82,suppliers);
  const d=input.dependencies, original=input.original_authority,crop=input.crop_authority;
  check("dependencies:original-order",canon(d.original622_order)===canon(original.original622_order));
  check("dependencies:original-count",d.original622_order.length===100);
  for(const m of d.original622_order){
    check("record:"+m+":original",canon(d.original622_records[m])===canon(original.original622_records[m]));
    check("record:"+m+":single-admitted-input",canon(d.original622_records[m])===canon(crop.records[m]));
  }
  const cropModule="P196.NeutralNineCap.EightBulkLeftBoundaryCropClock";
  check("dependencies:crop-complete",canon(d.accepted_crop.complete_record)===canon(crop.records[cropModule]));
  check("dependencies:accepted101",Object.keys(d.accepted_records).length===101&&d.accepted_order.length===101);
  check("dependencies:target-order",canon(d.target_order)===canon(input.api.targets.map(t=>t.module)));
  check("dependencies:logical104",d.logical_order.length===104&&new Set(d.logical_order).size===104);
  const all=new Set(d.logical_order),visited=new Set(),active=new Set(),targetMap=Object.fromEntries(d.targets.map(t=>[t.module,t]));
  function walk(m){
    if(visited.has(m))return;if(active.has(m))throw Error("cycle "+m);active.add(m);
    const r=d.accepted_records[m]??targetMap[m];if(!r)throw Error("missing "+m);
    for(const dep of r.imports||[])if(dep.startsWith("P196.")){check("closure:"+m+"->"+dep,all.has(dep));walk(dep);}
    active.delete(m);visited.add(m);
  }
  for(const m of d.target_order)walk(m);
  check("dependencies:computed-transitive-closure104",visited.size===104&&d.logical_order.every(m=>visited.has(m)),visited.size);
  check("dependencies:no-map-union",d.runtime_input_map===null&&d.accepted_object_union_created===false);
  check("dependencies:no-compile-plan",d.compile_plan===null);
  const diag=input.diagnosis;
  check("failure:strict-pin",pinEq(G.textPin(input.strict_log),diag.observed_first_target.strict_log));
  const stripped=input.native_raw.split("\n").map(l=>l.replace(/^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:\.\d+)?Z /,"")).join("\n");
  check("failure:strict-contained-in-saved-original",stripped.includes(input.strict_log));
  check("failure:observed-exit",diag.observed_first_target.exit_code===1&&diag.observed_first_target.timeout===false&&diag.observed_first_target.accepted_endpoint_count===0);
  check("failure:unrun-successors",diag.successor_observation.every(x=>x.status==="UNRUN_NO_OBSERVED_NATIVE_FAILURE"));
  for(const line of [82,77,130,183,233,286,327,354])check("failure:diagnostic-line:"+line,input.strict_log.includes(".lean:"+line+":"));
  check("failure:sorryAx-rejected",input.strict_log.includes("sorryAx")&&diag.observed_first_target.axiom_audit_status.startsWith("REJECTED"));
  check("limits:exact-source-options",input.current_sources.every(s=>s.includes("set_option maxHeartbeats 4000000")&&s.includes("set_option maxRecDepth 1000")&&s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false")));
  const local=P.declarations(bodies["ddff95b45104361ed4984b36e08de9a58c36a8ab"]);
  for(const name of ["low_succ","high_succ"]){const q=local.find(x=>x.name===name);check("supplier:"+name+":current-cell-bound",q.header.includes("(hj : j<Q.length)"));check("supplier:"+name+":successor-term",q.header.includes("(j+1)"));}
  check("supplier:original-frames",input.api.targets.every(t=>t.literal_frame_authority.git_blob==="f846c0786ad091e9ccf95b5d0454a0ee880b93fb"));
  check("foundation:width4-trace",input.current_sources[0].includes("(hw : 4≤(R 0).length)")&&input.current_sources[0].includes("j≤11"));
  check("late:width3-trace",input.current_sources[2].includes("(hw : 3≤(R 0).length)")&&input.current_sources[2].includes("j≤10"));
  check("no-compiler-or-original-actions",Object.values(d.actions).every(n=>n===0));
  findings.push({id:"observed-failure",status:"REPAIRED_SOURCE_ONLY",statement:"Only the foundation was executed and failed. The two successors were unreached."});
  findings.push({id:"same-history",status:"PRESERVED",statement:"All five entire public declarations and 36 headers are unchanged, including one common k, R, positive return and exact width/index hypotheses."});
  findings.push({id:"normalization",status:"DEFINITIONAL_SOURCE_REPAIR",statement:"All 41 edits consist of two record-layout changes and 39 explicit restatements of existing equations at normalized numeral indices."});
  findings.push({id:"dependency-input",status:"EXACT",statement:"The 101 complete accepted records match one admitted Crop623 authority. The three targets are pending and create no accepted union."});
  findings.push({id:"proof-status",status:"UNCOMPILED",statement:"Static author checks do not establish Lean acceptance. Original failed sorryAx output remains rejected."});
  return {schema:"e8-seven-fifteen-three-normalization-repair02-static-checks-v1",status:"PASS_SOURCE_STATIC_ONLY_UNCOMPILED",check_count:checks.length,pass_count:checks.filter(c=>c.pass).length,fail_count:checks.filter(c=>!c.pass).length,findings,checks};
})

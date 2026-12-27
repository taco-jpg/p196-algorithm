function checkEarlyLookup(I,H) {
  const checks=[];
  const check=(id,ok,evidence)=>checks.push({id,pass:!!ok,evidence});
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const pin=s=>H(s);
  const text=k=>I.records[k].content;
  function declaration(s,name) {
    const r=new RegExp("^(?:(?:private|noncomputable)\\s+)?(?:theorem|def|structure)\\s+"+name+"(?=\\s|\\(|:)","m");
    const m=r.exec(s); if(!m)throw Error("Missing declaration: "+name);
    const tail=s.slice(m.index),next=/\n(?:(?:private|noncomputable)\s+)?(?:theorem|def|structure)\s+/.exec(tail);
    return tail.slice(0,next?next.index+1:tail.length);
  }
  function publicType(key,name) {
    const d=declaration(text(key),name),start=d.indexOf(name)+name.length,end=d.indexOf(" := by",start);
    if(end<0)throw Error("Missing proof delimiter: "+name);
    return d.slice(start,end);
  }
  function callers(raw) {
    let depth=0,b="",names=[],outerDone=false;
    for(const c of raw) {
      if(c==="("){if(depth===0)b="";else b+=c;depth++;continue;}
      if(c===")"){depth--;if(depth===0){const n=b.slice(0,b.indexOf(":")).trim();names.push(...n.split(/\s+/));}else b+=c;continue;}
      if(depth>0)b+=c;
      else if(c===":"){outerDone=true;break;}
    }
    if(!outerDone)throw Error("Missing result colon");
    return names;
  }
  function auditTypes(key) {
    const s=text(key),out=[],re=/^example\b/gm;let m;
    while((m=re.exec(s))){const start=m.index+"example".length,end=s.indexOf(" :=",start);if(end<0)throw Error("Missing audit delimiter");out.push(s.slice(start,end));}
    return out;
  }
  check("scope.schema",I.schema==="p196-bounded-early-clock-supplier-input-v1",I.schema);
  check("scope.prior_commit",I.prior_publication.commit==="d96b1a6e93a95d09718b627e1cfe4ffdbe201648",I.prior_publication);
  check("scope.no_repeat_point_queries",I.prior_publication.reexecuted_in_this_followup===false&&I.operations.new_table_queries===0,I.prior_publication.reexecuted_in_this_followup);
  for(const [k,v]of Object.entries(I.records)){
    const q=pin(v.content);
    for(const field of ["bytes","git_blob","sha256"])check("input."+k+"."+field,q[field]===v.pin[field],{expected:v.pin[field],actual:q[field]});
    check("input."+k+".origin",/^[0-9a-f]{40}$/.test(v.origin.commit)&&typeof v.origin.path==="string",{commit:v.origin.commit,path:v.origin.path});
    if(v.path_binding)check("input."+k+".actual_path",v.path_binding.entry.sha===q.git_blob&&v.path_binding.entry.size===q.bytes,v.path_binding.entry);
  }
  for(const [k,v]of Object.entries(I.prior_accepted_records)){
    const q=pin(v.content);
    check("prior_acceptance."+k+".pin",same(q,v.pin),q);
  }
  const spec=[
    ["two_ten_source","two_ten_twelve_incoming_cover",["p","L","ha","hL","hhead","hsecond"],"two_ten_audit",0],
    ["two_ten_source","late_two_ten_twelve_incoming",["t","L","d","hcan","ht100","hhead","hsecond"],"two_ten_audit",1],
    ["five_small_source","five_small_incoming_cover",["p","L","ha","hL","hhead","hsecond"],"five_small_audit",0],
    ["five_actual_source","actual196_five_small_incoming",["t","U","h","ht","hcan","hhead","hsecond"],"five_actual_audit",0],
    ["previous_columns_source","previous_columns",["t","L","d","ht","hcan"],null,0],
    ["strong_source","strong_four_five_incoming",["t","L","W","d","e","g","ht","hstrong"],"strong_audit",0],
    ["four_entry_source","complete_four_first_hit",["t","L","W","d","e","g","ht","hcan","hfirst","hpal","hfull","hg","hov"],null,0],
    ["s_selector_source","actual196_ten_eight_seventeen_affine_incoming_profile",["k","W","a","b","f","d","hk","hcanon","hW","ha","hb","hf","h0","h1","h2"],null,0],
    ["global_source","actual196_outer_one_tail",["t","d","W","hc","hzero"],null,0]
  ];
  const interfaces={};
  for(const [key,name,order,audit,idx]of spec){
    const raw=publicType(key,name),actual=callers(raw);
    check("interface."+name+".callers",same(actual,order),actual);
    if(audit)check("interface."+name+".literal_audit",raw.trim()===auditTypes(audit)[idx].trim(),{source:pin(raw.trim()),audit:pin(auditTypes(audit)[idx].trim())});
    interfaces[name]={origin:I.records[key].origin,source_pin:I.records[key].pin,raw_public_type:raw,full_public_type:raw.trim(),raw_pin:pin(raw),callers:actual,audit_origin:audit?I.records[audit].origin:null,audit_type:audit?auditTypes(audit)[idx]:null};
  }
  const types=Object.fromEntries(Object.entries(interfaces).map(([k,v])=>[k,v.raw_public_type]));
  check("clock.previous_positive_only",types.previous_columns.includes("(ht : 0 < t)")&&!types.previous_columns.includes("100 ≤")&&!types.previous_columns.includes("2 ≤"),types.previous_columns);
  check("clock.previous_same_row",types.previous_columns.includes("Canonical (orbit 196 (t - 1)) e K"),"exact t-1 canonical row");
  check("clock.previous_width",types.previous_columns.includes("nextWidth (columnSum e K) K = L"),"exact next width");
  check("clock.previous_all_columns",types.previous_columns.includes("∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i"),"complete join");
  check("clock.five_actual_positive",types.actual196_five_small_incoming.includes("(ht : 0 < t)")&&!types.actual196_five_small_incoming.includes("100 ≤"),types.actual196_five_small_incoming);
  check("clock.five_actual_reuses_public_previous",text("five_actual_source").replace(/\s+/g," ").includes("previous_columns t U h ht hcan"),"literal five-argument public application");
  check("clock.two_ten_generic",types.two_ten_twelve_incoming_cover.includes("(hL : 2 ≤ L)")&&!types.two_ten_twelve_incoming_cover.includes("orbit"),types.two_ten_twelve_incoming_cover);
  check("clock.two_ten_late_separate",types.late_two_ten_twelve_incoming.includes("(ht100 : 100 ≤ t)")&&types.late_two_ten_twelve_incoming.includes("nextColumns (columnSum d L) L"),types.late_two_ten_twelve_incoming);
  check("clock.strong110",types.strong_four_five_incoming.includes("(ht : 110 ≤ t)")&&types.strong_four_five_incoming.includes("StrongFourFirstHit"),types.strong_four_five_incoming);
  check("clock.four_entry_extra_hypotheses",["110 ≤ t","∀ s, s ≤ t → ¬ Palindrome","Palindrome (orbit 196 (t + 1))","FullProfiledRun t L 4","Canonical (orbit 196 (t - 4))","carry (columnSum g W) W = 1"].every(s=>types.complete_four_first_hit.includes(s)),"complete first-hit/run/palindrome assumptions retained");
  check("clock.selector_third_domain",types.actual196_ten_eight_seventeen_affine_incoming_profile.includes("(hf : f ≤ 1)")&&types.actual196_ten_eight_seventeen_affine_incoming_profile.includes("(h2 : columnSum d W 2 = 2+f+9*b)"),"no third4 specialization from this public endpoint");
  check("clock.selector_positive_bound",types.actual196_ten_eight_seventeen_affine_incoming_profile.includes("(hk : 3 ≤ k)"),"k>=3 retained");
  check("clock.global_all_times",!/\(h\w*\s*:\s*(?:0|1|2|3|100)\s*[<≤]\s*t/.test(types.actual196_outer_one_tail)&&types.actual196_outer_one_tail.includes("columnSum d W 1 ≤ columnSum d W 2 + 2"),types.actual196_outer_one_tail);
  const definitions={};
  for(const [key,names]of [
    ["two_ten_source",["TwoTenTwelveNongrowingPorts","TwoTenTwelveGrowingPorts","TwoTenTwelveIncomingCover","TwoTenTwelveLateCover"]],
    ["five_small_source",["FiveSmallIncomingCover"]],
    ["five_actual_source",["ActualFiveSmallIncoming"]],
    ["four_entry_source",["StrongFourFirstHit"]],
    ["strong_source",["StrongFourFiveIncoming"]]
  ])for(const name of names)definitions[name]={origin:I.records[key].origin,text:declaration(text(key),name)};
  const ng=definitions.TwoTenTwelveNongrowingPorts.text,g=definitions.TwoTenTwelveGrowingPorts.text;
  for(const s of ["carry p L = 0","nextWidth p L = L","p 0 = 1","p 1 = 6","nextColumns p L 1 = 12"])check("cover.two_ten_ng."+s,ng.includes(s),s);
  for(const s of ["carry p L = 1","p 0 = 11","p 1 = 8","p 1 = 17","nextColumns p L 1 = 10"])check("cover.two_ten_g."+s,g.includes(s),s);
  check("cover.two_ten_no_third",!/(?:^|[∧∨(])\s*p\s+2\s*=/m.test(ng)&&!/(?:^|[∧∨(])\s*p\s+2\s*=/m.test(g),"third input column is not fixed by these definitions");
  const f=definitions.FiveSmallIncomingCover.text;
  for(const s of ["p 0 = 2","p 1 = 12","p 0 = 14","p 1 = 9","4 + carry p (L - 2)"])check("cover.five."+s,f.includes(s),s);
  check("cover.five_no_third",!/(?:^|[∧∨(])\s*p\s+2\s*=/m.test(f),"third input column is not fixed by this cover");
  const comparisons=[
    ["two_ten_acceptance","two_ten_source","two_ten_audit"],
    ["strong_acceptance","strong_source","strong_audit"]
  ];
  for(const [a,s,u]of comparisons){
    const q=JSON.parse(text(a));
    check("accepted."+a+".status",q.status==="passed"&&q.verification_scope==="TARGET_ONLY",{status:q.status,scope:q.verification_scope});
    check("accepted."+a+".source",q.source.blob===I.records[s].pin.git_blob&&q.source.sha256===I.records[s].pin.sha256&&q.source_commit===I.records[s].origin.commit,q.source);
    check("accepted."+a+".audit",q.imported_audit_source.blob===I.records[u].pin.git_blob&&q.imported_audit_source.sha256===I.records[u].pin.sha256,q.imported_audit_source);
    check("accepted."+a+".integration_limit",q.canonical_active_integration==="BLOCKED_SEPARATE_GATE_REQUIRED",q.canonical_active_integration);
    check("accepted."+a+".axioms",Object.values(q.observed_axioms).flat().every(x=>["propext","Quot.sound","Classical.choice"].includes(x)),q.observed_axioms);
  }
  for(const [a,s,u]of [["five_small","five_small_source","five_small_audit"],["five_actual","five_actual_source","five_actual_audit"]]){
    const q=JSON.parse(I.prior_accepted_records[a].content);
    check("accepted."+a+".source_audit",q.status==="passed"&&q.source.blob===I.records[s].pin.git_blob&&q.imported_audit_source.blob===I.records[u].pin.git_blob,{status:q.status,source:q.source,imported_audit:q.imported_audit_source});
    check("accepted."+a+".integration_limit",q.canonical_active_integration==="BLOCKED_SEPARATE_GATE_REQUIRED",q.canonical_active_integration);
  }
  for(const [module,key]of [["P196.Direct196Overflow.ZeroGapASecondActual","previous_columns_source"],["P196.Direct196Nongrowth.FourEntryStrong","four_entry_source"]]){
    const r=I.selected_dependency_rows.find(x=>x.module===module);
    check("dependency."+module+".exact_source",r.inventory_row.source.bytes===I.records[key].pin.bytes&&r.inventory_row.source.sha256===I.records[key].pin.sha256,{source:r.inventory_row.source,pin:I.records[key].pin});
    check("dependency."+module+".acceptance_preserved",same(r.inventory_row.original_acceptance,r.current_carrier_row.original_acceptance),r.inventory_row.original_acceptance);
  }
  const prev=I.selected_dependency_rows.find(x=>x.module==="P196.Direct196Overflow.ZeroGapASecondActual");
  check("dependency.previous.kernel_key",prev.inventory_row.original_acceptance.replay_key==="25c3bef4d0864e0b7f35f77d4c14766535a51304a265131b56723469a6aff69e",prev.inventory_row.original_acceptance);
  check("dependency.previous.imports",same(prev.current_carrier_row.direct_imports,["P196.Direct196Overflow.ZeroGap196Strong","P196.Direct196Overflow.ZeroGapASecond"]),prev.current_carrier_row.direct_imports);
  const global=JSON.parse(I.prior_accepted_records.global.content);
  check("dependency.global.accepted_source",global.status==="STANDALONE_ACCEPTED_MODULE"&&global.source_sha256===I.records.global_source.pin.sha256,{status:global.status,sha256:global.source_sha256});
  check("lookup.bounded_not_absence",I.bounded_lookup.repository_wide_absence_claim===false,I.bounded_lookup.repository_wide_absence_claim);
  check("lookup.thirteen_matching_comments",I.bounded_lookup.matching_comments.length===13,{snapshot_comments:I.bounded_lookup.issue505_comment_count,matching:I.bounded_lookup.matching_comments.length});
  check("lookup.no_new_exclusion_or_acceptance",I.new_lean_acceptance===false&&I.all_times_exclusion_claim===false,{new_lean_acceptance:I.new_lean_acceptance,all_times_exclusion_claim:I.all_times_exclusion_claim});
  for(const [k,v]of Object.entries(I.operations))check("operation."+k,v===0,v);
  const candidateNames=["NgCell","ng_cell","ng_0_0_10","growing_head_ten","ng_s_second","growing_s_second"];
  const pending_private_candidates=candidateNames.map(name=>({name,origin:I.records.s_selector_source.origin,source_pin:I.records.s_selector_source.pin,whole_declaration:declaration(text("s_selector_source"),name),status:"REVIEWED_SOURCE_ONLY_NATIVE_PENDING_NOT_ACCEPTED_DONOR"}));
  return {schema:"p196-bounded-early-clock-supplier-checks-v1",status:checks.every(x=>x.pass)?"PASS_DOCUMENTARY_LOOKUP_ONLY":"FAIL",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,interfaces,definitions,pending_private_candidates,execution:{lean:0,scalar_census:0,table_queries:0,original:0,binary:0,native:0,ref:0},new_mathematical_acceptance:false};
}

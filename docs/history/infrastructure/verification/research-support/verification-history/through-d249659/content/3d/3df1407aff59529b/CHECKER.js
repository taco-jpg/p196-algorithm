function check(input) {
  const H = new Function(input.utilities.hash.body)();
  const D = new Function("return " + input.utilities.decl.body)();
  const checks = [];
  const ok = (name, value, detail = null) => checks.push({name, pass: !!value, ...(detail === null ? {} : {detail})});
  const eq = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  const norm = x => x.replace(/\s+/g," ").trim();
  const pinEq = (a,b) => a && b && a.git_blob === b.git_blob && a.sha256 === b.sha256 && a.bytes === b.bytes;
  function pins(x,path) {
    if (!x || typeof x !== "object") return;
    if (typeof x.body === "string" && x.pin) {
      ok(path + ".whole_hash", pinEq(H.pin(x.body),x.pin));
      return;
    }
    for (const [k,v] of Object.entries(x)) pins(v,path+"."+k);
  }
  pins(input,"input");
  const s = input.selected.SOURCE.body;
  const c = JSON.parse(input.selected.CONTRACTS.body);
  const p = JSON.parse(input.selected.PLAN.body);
  const old = JSON.parse(input.parent.PLAN.body);
  const module = "P196.OriginalForwardInvariant.ReadyPrefixRecognizer";
  const publicNames = [
    "readyPrefixDFA_accepts","readyPrefixDFA_seed","readyPrefixDFA_first",
    "readyPrefixDFA_closed","readyPrefixDFA_step",
    "original_ready_prefix_guard_restriction",
    "original_exact_prefix_guard_restriction"
  ];
  const queryNames = ["readyPrefixDFA",...publicNames].map(n => module+"."+n);
  function independentHeader(name,kind="theorem") {
    const needle = kind+" "+name;
    const at = s.indexOf("\n"+needle+" ");
    if(at < 0) throw Error("declaration missing: "+name);
    const begin = at+1;
    const end = s.indexOf(":=",begin);
    if(end<0) throw Error("assignment missing: "+name);
    return s.slice(begin,end).trim();
  }
  function fullType(header,name,kind="theorem") {
    const a = header.slice((kind+" "+name).length).trim();
    let depth=0,colon=-1;
    for(let i=0;i<a.length;i++) {
      if("([{".includes(a[i])) depth++;
      else if(")]}".includes(a[i])) depth--;
      else if(a[i] === ":" && depth === 0) { colon=i; break; }
    }
    if(colon<0) throw Error("type delimiter missing: "+name);
    const bs=a.slice(0,colon).trim(), result=a.slice(colon+1).trim();
    return bs ? "∀ "+bs+",\n    "+result : result;
  }
  ok("selected.module",c.module===module && p.targets[0].module===module);
  ok("selected.source_pins",pinEq(c.source,input.selected.SOURCE.pin) && pinEq(p.targets[0].source,input.selected.SOURCE.pin));
  ok("selected.audit_pins",pinEq(p.targets[0].audit,input.selected.FULL.pin) && pinEq(p.targets[0].imported_audit,input.selected.IMPORTED.pin));
  ok("selected.contract_pin",pinEq(p.targets[0].contracts,input.selected.CONTRACTS.pin));
  ok("public.seven_names",eq((s.match(/^theorem [A-Za-z0-9_]+/gm)||[]).map(x=>x.slice(8)),publicNames));
  ok("public.contract_order",eq(c.theorems.map(x=>x.name),publicNames));
  ok("public.concrete_dfa",s.includes("def readyPrefixDFA : DFA 109744 :=\n  union exceptionDFA memoryDFA"));
  ok("public.dfa_type_audit",input.selected.FULL.body.includes("example : DFA 109744 := @"+module+".readyPrefixDFA"));
  for(const name of publicNames) {
    const h=independentHeader(name), row=c.theorems.find(x=>x.name===name);
    ok("header."+name,row && h===row.header);
    const type=fullType(h,name);
    ok("type."+name,row && type===row.full_type);
    ok("full_audit."+name,norm(input.selected.FULL.body).includes(norm("example : "+type+" := @"+module+"."+name)));
  }
  ok("full_audit.example_count",(input.selected.FULL.body.match(/^example /gm)||[]).length===8);
  ok("full_audit.parent_open",input.selected.FULL.body.includes("open _root_.P196.OriginalForwardInvariant.FoldedPrefix4194"));
  ok("full_audit.target_open",input.selected.FULL.body.includes("open _root_."+module));
  const query = text => (text.match(/^#print axioms .+$/gm)||[]).map(x=>x.slice(14).trim());
  ok("queries.source",eq(query(s).map(n=>module+"."+n),queryNames));
  ok("queries.full",eq(query(input.selected.FULL.body),queryNames));
  ok("queries.imported",eq(query(input.selected.IMPORTED.body),queryNames));
  ok("queries.descriptors",eq(c.query_names,queryNames) && eq(c.queries,[8,0,8,8]) && eq(p.targets[0].queries,[8,0,8,8]));
  ok("source.no_prohibited_shortcut",!(/\b(?:sorry|admit|native_decide|by_contra|axiom|unsafe)\b/.test(s)));
  ok("source.no_table_orbit_eval",!/#eval|decide \+kernel|Lychrel196\.orbit|forwardPrefix\s*\[/.test(s));
  ok("source.no_redefined_semantics",!/^def (?:Word|Ready|Admissible|Closed|Safe|stepWord|nextColumns|nextWidth|PrefixGuard)\b/m.test(s));
  ok("source.no_bare_prefix_binder",!/[({]\s*prefix\s*[:)]/.test(s));
  ok("source.English_comments",!/[\u3400-\u9fff]/.test(s));
  ok("source.Ready_qualified",c.theorems[0].binders.includes("(ready : Ready w)") && c.theorems[4].binders.includes("(ready : Ready w)"));
  ok("source.original_closed_no_extra_premise",c.theorems[3].full_type==="Closed readyPrefixDFA");
  ok("source.no_guard_safe_claim",!c.theorems.some(x=>/\bSafe readyPrefixDFA\b/.test(x.full_type)));
  ok("source.exact_scope_visible",c.theorems[6].full_type.includes("(readyM : ∀ w : Word, M.accepts w → Ready w)"));
  ok("source.fixed_finite_count",4*(4*(19*(19*19)))===109744 && c.recognizer_state_count===109744);
  const memoryFinal=D(s,"memoryFinal");
  for(const fragment of [
    "| .empty, _ => False","| .one _, none => False",
    "| .one a, some c => Mem Agent124.FwdW3.fset [a.val, c, a.val]",
    "| .two a b, none => Mem Agent124.FwdW3.fset [a.val, b.val, b.val]",
    "| .two a b, some c => Mem Agent124.FwdW3.fset [a.val, b.val, c]",
    "| .three a b c, _ => Mem Agent124.FwdW3.fset [a.val, b.val, c.val]"
  ]) ok("final_case."+fragment.split("=>")[0].trim(),memoryFinal.includes(fragment));
  const saturation=D(s,"memoryStep");
  ok("memory.saturated_transition",saturation.includes("| .three a b c, _ => .three a b c"));
  ok("memory.every_suffix",D(s,"memoryRun_three").includes("(xs : List Nat)") && D(s,"memoryRun_three").includes("induction xs"));
  ok("memory.mod_bound_before_identification",D(s,"memory_ready_prefix").includes("Nat.mod_eq_of_lt smallA") && D(s,"memory_ready_prefix").includes("Nat.mod_eq_of_lt smallB") && D(s,"memory_ready_prefix").includes("Nat.mod_eq_of_lt smallC"));
  ok("memory.same_original_bounds",(D(s,"memory_ready_prefix").match(/ready\.2\.2\.1/g)||[]).length===6);
  ok("memory.all_four_decode_cases",D(s,"memory_decode_encode").includes("cases s") && D(s,"memoryDecode").includes("else .three a b c"));
  ok("memory.run_original_api",D(s,"memory_decode_run").includes("rw [DFA.run_cons, ih]"));
  ok("exceptions.original_exact_reuse",D(s,"readyPrefixDFA_accepts").includes("exception_accepts, exceptionWords_iff"));
  ok("closure.same_original_admissible",D(s,"readyPrefixDFA_closed").includes("ready_foldPrefix ad") && D(s,"readyPrefixDFA_closed").includes("prefix_guard_original_closed L q ad selected"));
  ok("step.original_ready_api",D(s,"readyPrefixDFA_step").includes("ready_step_accepted readyPrefixDFA readyPrefixDFA_closed ready accepted"));
  ok("restriction.same_intersection",D(s,"original_ready_prefix_guard_restriction").includes("intersection M readyPrefixDFA") && D(s,"original_ready_prefix_guard_restriction").includes("intersection_safe M readyPrefixDFA safeM"));
  ok("restriction.full_equivalence_same_w",D(s,"original_exact_prefix_guard_restriction").includes("readyM w (subset w accepted)") && D(s,"original_exact_prefix_guard_restriction").includes("recognizes w selected.2.1"));
  const imports = text => (text.match(/^import \S+$/gm)||[]).map(x=>x.slice(7));
  ok("imports.target",eq(imports(s),p.targets[0].imports));
  ok("imports.only_parent_and_original_recognizer",eq(imports(s),["P196.OriginalForwardInvariant.FoldedPrefix4194","P196.OriginalArithmeticGuard.Recognizer"]));
  ok("imports.no_pending_guard5",!s.includes("OriginalForwardImage"));
  const owner3=JSON.parse(input.owner.product_restoration.body), owner4=JSON.parse(input.owner.recognizer_restoration.body);
  const product=owner3.rows.find(x=>x.module==="P196.OriginalArithmeticGuard.Product");
  const recognizer=owner4.rows.find(x=>x.module==="P196.OriginalArithmeticGuard.Recognizer");
  ok("provider.inherited_count",Object.keys(old.providers).length===32);
  for(const [m,row] of Object.entries(old.providers)) ok("provider.literal."+m,eq(p.providers[m],row));
  const admitted3=JSON.parse(input.owner.product_admission.body), admitted4=JSON.parse(input.owner.recognizer_admission.body);
  for(const [row,admission,body,key] of [
    [product,admitted3,input.api.product.body,"Product"],
    [recognizer,admitted4,input.api.recognizer.body,"Recognizer"]
  ]) {
    ok("provider.new_literal."+key,eq(p.providers[row.module],row));
    ok("provider.source_body."+key,pinEq(H.pin(body),row.source));
    ok("provider.imports."+key,eq(imports(body),row.imports));
    const a=admission.accepted.find(x=>x.module===row.module);
    ok("authority.admitted_pair."+key,pinEq(a.source,row.source)&&pinEq(a.object,row.object));
    ok("authority.original_source_pass."+key,row.original_receipt.status==="PASS"&&row.original_receipt.exit_code===0&&row.original_receipt.adoptable_object===true);
    ok("authority.original_source_identity."+key,pinEq(row.original_receipt.source,row.source)&&pinEq(row.original_receipt.candidate_object,row.object));
    ok("authority.qualified_source_exact."+key,eq(row.qualified_receipt.original,row.original_receipt));
    ok("authority.imported_type_pass."+key,row.qualified_receipt.status==="PASS"&&row.qualified_receipt.usable_fresh_object===true&&row.qualified_receipt.imported_type_audit.status==="PASS"&&row.qualified_receipt.imported_type_audit.exit_code===0);
    ok("authority.original_gate_scope."+key,row.qualified_receipt.imported_type_audit.separate_official_object_checker===false&&row.original_receipt.original_invocations===1);
    const ax=[...row.original_receipt.printed_axioms,...row.qualified_receipt.imported_type_audit.printed_axioms];
    ok("authority.allowed_axioms."+key,ax.every(x=>x.axioms.every(a=>["propext","Classical.choice","Quot.sound"].includes(a))));
    ok("authority.no_followup_replay."+key,row.source_compiler_calls_in_followup===0);
  }
  ok("provider.exact_total",Object.keys(p.providers).length===34&&p.provider_count===34);
  ok("pending.literal_parent",eq(p.pending_providers[old.targets[0].module],old.targets[0]));
  ok("pending.exact_count",Object.keys(p.pending_providers).length===1&&p.pending_provider_count===1);
  ok("target.uncompiled",p.targets[0].status==="SOURCE_ONLY_UNCOMPILED"&&p.targets[0].source_invocations===0&&p.targets[0].object===null);
  const all={...p.providers,...p.pending_providers,[module]:p.targets[0]};
  const standard=new Set(p.standard_roots);
  let edgeCount=0;
  for(const [m,row] of Object.entries(all)) {
    const g=row.imports.filter(x=>!standard.has(x));
    ok("graph.literal."+m,eq(g,p.graph[m]));
    ok("graph.parents_exist."+m,g.every(x=>all[x]!==undefined));
    edgeCount+=g.length;
  }
  const done=new Set,active=new Set,top=[];
  function visit(m) {if(done.has(m))return;if(active.has(m))throw Error("cycle "+m);active.add(m);for(const n of p.graph[m])visit(n);active.delete(m);done.add(m);top.push(m);}
  visit(module);
  ok("graph.complete_minimal",done.size===36&&Object.keys(all).length===36&&p.node_count===36&&p.reachable_node_count===36);
  ok("graph.edges",edgeCount===55&&p.project_import_edges===55);
  ok("graph.topological",eq(top,p.topological_order));
  ok("scope.no_actions",["native_actions","provider_replays","object_acquisitions","ref_actions"].every(k=>p[k]===0));
  const apiCalls = {
    product:["packState","leftState","rightState","leftState_pack","rightState_pack","union","union_accepts","intersection","intersection_accepts","intersection_closed","intersection_safe"],
    recognizer:["exceptionDFA","exception_accepts","exceptionWords_iff"],
    core:["Ready","Closed","Safe","ready_step_accepted"],
    dfa:["start","run","accepts","run_cons"],
    numeric:["ready_foldPrefix"]
  };
  for(const [key,names] of Object.entries(apiCalls)) {
    for(const name of names) {
      let decl;try{decl=D(input.api[key].body.replace(/^@\[[^\n]*\][ \t]+(?=theorem )/gm,""),name);}catch{}
      ok("api."+key+"."+name,typeof decl==="string"&&decl.length>0);
    }
  }
  ok("api.parent.full_source",input.parent.SOURCE.body.includes("theorem prefix_guard_original_closed")&&input.parent.SOURCE.body.includes("def PrefixGuard"));
  ok("prior.finite_nfa_generic_only",input.prior_art.finite_nfa.body.includes("theorem exists_dfa")&&!input.prior_art.finite_nfa.body.includes("def PrefixGuard"));
  ok("prior.forward_image_interface",input.prior_art.forward_recognizer.body.includes("Ready w ∧ A.accepts w ∧ v = stepWord w"));
  ok("prior.existing_accepted_exception",input.api.recognizer.body.includes("theorem exceptionWords_iff")&&input.api.recognizer.body.includes("def exceptionDFA : DFA 4"));
  function encode(m) {
    const tag=m.length, a=m[0]||0,b=m[1]||0,c=m[2]||0;
    return tag*6859+a*361+b*19+c;
  }
  function decode(s) {
    const tag=Math.floor(s/6859),v=s%6859,a=Math.floor(v/361),b=Math.floor((v%361)/19),c=v%19;
    return tag===0?[]:tag===1?[a]:tag===2?[a,b]:[a,b,c];
  }
  const memories=[[],[0],[18],[0,18],[18,0],[0,9,18],[18,18,18],[6,13,13]];
  for(let i=0;i<memories.length;i++)ok("fixture.codec."+i,encode(memories[i])>=0&&encode(memories[i])<27436&&eq(decode(encode(memories[i])),memories[i]));
  function scan(xs) {let m=[];for(const x of xs)if(m.length<3)m=[...m,x%19];return m;}
  function shape(m,c) {if(!m.length)return null;if(m.length===1)return c===null?null:[m[0],c,m[0]];if(m.length===2)return[m[0],m[1],c===null?m[1]:c];return m;}
  const fixtures=[
    [[],null,null],[[],18,null],[[7],null,null],[[7],18,[7,18,7]],
    [[15],16,[15,16,15]],[[6,13],null,[6,13,13]],[[7,9],12,[7,9,12]],
    [[6,13,13],null,[6,13,13]],[[6,13,13,0],18,[6,13,13]],
    [[18,0,18,9,9],0,[18,0,18]],[[1,2,3,4,5,6],null,[1,2,3]]
  ];
  for(let i=0;i<fixtures.length;i++) {
    const [xs,c,expected]=fixtures[i],full=[...xs,...(c===null?[]:[c]),...xs.slice().reverse()];
    ok("fixture.short_full_prefix."+i,eq(shape(scan(xs),c),expected)&&eq(full.length>=3?full.slice(0,3):null,expected));
  }
  ok("fixture.Ready_qualification_essential",eq(shape(scan([25,13]),null),[6,13,13])&&!eq(shape(scan([25,13]),null),[25,13,13]));
  const failed=checks.filter(x=>!x.pass);
  return {schema:"p196-ready-prefix4194-recognizer-author-result-v1",status:failed.length?"AUTHOR_CHECK_FINDINGS":"PASS_AUTHOR_SOURCE_METADATA_CHECKS_SOURCE_ONLY",passed:checks.length-failed.length,failed:failed.length,checks,findings:failed,execution:{javascript_checker:1,lean:0,kernel:0,provider_replay:0,object_acquisition:0,old_table_lookup_or_closure:0,orbit_or_inverse_generation:0},scope:"New source/API/metadata and finite-memory fixtures only. No native acceptance."};
}

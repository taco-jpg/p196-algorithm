"use strict";
return function check(I) {
  const H = new Function(I.utilities.hash.body)();
  const D = new Function("return " + I.utilities.declaration.body)();
  const checks = [];
  const eq = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  const norm = s => s.replace(/\s+/g," ").trim();
  const add = (id,ok,detail) => checks.push({id,pass:!!ok,...(detail===undefined?{}:{detail})});
  function pin(id,r) {
    const p=H.pin(r.body);
    add(id,p.git_blob===r.pin.git_blob && p.sha256===r.pin.sha256 && p.bytes===r.pin.bytes);
  }
  function decl(s,n) { return D(s,n).split("\n#print")[0].trim(); }
  function splitArguments(s) {
    const out=[]; let start=-1; const stack=[];
    const pairs={"(":")","[":"]","{":"}","⟨":"⟩"};
    for(let i=0;i<s.length;i++) {
      const c=s[i];
      if(start<0 && !/\s/.test(c)) start=i;
      if(pairs[c]) stack.push(pairs[c]);
      else if(stack.length && c===stack[stack.length-1]) stack.pop();
      if(start>=0 && /\s/.test(c) && stack.length===0) { out.push(s.slice(start,i)); start=-1; }
    }
    if(start>=0) out.push(s.slice(start));
    if(stack.length) throw Error("unclosed application");
    return out;
  }
  function calls(s,marker) {
    const out=[];let pos=0;
    while((pos=s.indexOf(marker,pos))>=0) {
      const line=s.lastIndexOf("\n",pos)+1;
      const base=s.slice(line,pos).match(/^ */)[0].length;
      let end=s.indexOf("\n",pos);
      if(end<0)end=s.length;
      while(end<s.length) {
        let next=s.indexOf("\n",end+1);if(next<0)next=s.length;
        const lineText=s.slice(end+1,next);
        if(lineText.trim() && lineText.match(/^ */)[0].length<=base)break;
        end=next;
      }
      out.push(splitArguments(s.slice(pos+marker.length,end).trim()));
      pos=end;
    }
    return out;
  }
  const sources={core:I.selected.core.source.body,consumer:I.selected.consumer.source.body};
  for(const [name,selected] of Object.entries(I.selected)) {
    for(const [part,r] of Object.entries(selected)) pin(name+"."+part+".identity",r);
    const src=selected.source.body,C=JSON.parse(selected.contracts.body);
    add(name+".english_source",!/[\u3400-\u9fff]/.test(src));
    add(name+".english_full",!/[\u3400-\u9fff]/.test(selected.full.body));
    add(name+".no_unsound_tokens",!/(?:^|\s)(?:sorry|admit|native_decide|unsafe|axiom)\b/m.test(src));
    add(name+".no_bare_prefix",!/(?<![A-Za-z0-9_])prefix(?![A-Za-z0-9_])/.test(src));
    add(name+".no_bare_by_contra",!/\bby_contra\b/.test(src));
    const ns=C.module.replace(/^P196\./,"");
    add(name+".namespace",src.includes("namespace "+ns+"\n") && src.endsWith("end "+ns+"\n"));
    const expected=C.query_order;
    const sq=[...src.matchAll(/^#print axioms ([^\n]+)$/gm)].map(m=>m[1].includes(".")?m[1]:ns+"."+m[1]);
    const fq=[...selected.full.body.matchAll(/^#print axioms ([^\n]+)$/gm)].map(m=>m[1]);
    const iq=[...selected.imported.body.matchAll(/^#print axioms ([^\n]+)$/gm)].map(m=>m[1]);
    add(name+".query_order_source",eq(sq,expected));
    add(name+".query_order_full",eq(fq,expected));
    add(name+".query_order_imported",eq(iq,expected));
    add(name+".query_counts",eq(C.query_counts,[expected.length,0,expected.length,expected.length]));
    add(name+".full_import",selected.full.body.startsWith("import "+C.module+"\n"));
    add(name+".separate_import",selected.imported.body.startsWith("import "+C.module+"\n"));
    for(const t of C.theorems) {
      const h=decl(src,t.short_name).split(" :=")[0];
      add(name+"."+t.short_name+".literal_header",h===t.header);
      const assertion=h.replace("theorem "+t.short_name,"example")+" :=\n  "+t.name+" "+t.arguments.join(" ");
      add(name+"."+t.short_name+".full_assertion",selected.full.body.includes(assertion));
    }
    for(const d of C.definitions) {
      add(name+"."+d.short_name+".literal_declaration",decl(src,d.short_name)===d.declaration);
      const parsed=decl(src,d.short_name).split(" : Prop :=")[1].trim();
      add(name+"."+d.short_name+".literal_body",parsed===d.body && !/private theorem|#print axioms/.test(parsed));
      const assertion="example "+d.binders+" : "+d.name+" "+d.arguments.join(" ")+" = ("+d.body+") := rfl";
      add(name+"."+d.short_name+".full_predicate",selected.full.body.includes(assertion));
    }
  }
  pin("parent.source",I.parent.source); pin("parent.full",I.parent.full); pin("parent.plan",I.parent.plan);
  for(const [name,r] of Object.entries(I.suppliers))pin("supplier."+name,r);
  pin("inverse",I.inverse); pin("argument",I.argument); pin("assessments",I.assessments);
  for(const a of I.api_slices) {
    const s=I.suppliers[a.supplier].body.replace(/^@\[[^\n]*\][ \t]+(?=theorem )/gm,"");
    add("api."+a.name,D(s,a.name)===a.declaration);
  }
  const parent=JSON.parse(I.parent.plan.body);
  const parentAll={...parent.providers,...parent.pending_providers,...Object.fromEntries(parent.targets.map(r=>[r.module,r]))};
  for(const [name,selected] of Object.entries(I.selected)) {
    const p=JSON.parse(selected.plan.body),rows={...p.providers,...p.pending_providers,...Object.fromEntries(p.targets.map(r=>[r.module,r]))};
    const standards=new Set(p.standard_roots),seen=new Set(),active=new Set(),order=[];
    function visit(m) {
      if(standards.has(m))return;
      if(active.has(m))throw Error("cycle:"+m);
      if(seen.has(m))return;
      if(!rows[m])throw Error("missing:"+m);
      active.add(m);for(const n of rows[m].imports)visit(n);active.delete(m);seen.add(m);order.push(m);
    }
    visit(p.targets[0].module);
    for(const [m,r] of Object.entries(p.providers)) add(name+".original."+m,eq(r,parent.providers[m]));
    for(const [m,r] of Object.entries(p.pending_providers)) {
      const original=parentAll[m] || JSON.parse(I.selected.core.plan.body).targets.find(x=>x.module===m);
      add(name+".pending."+m,!!original && eq(r,original) && r.object===null);
    }
    for(const [m,r] of Object.entries(rows))add(name+".graph."+m,eq(p.graph[m],r.imports));
    add(name+".all_reachable",seen.size===Object.keys(rows).length);
    add(name+".topological",eq(order,p.topological_order));
    add(name+".node_count",p.node_count===Object.keys(rows).length && p.reachable_node_count===seen.size);
    add(name+".row_counts",p.provider_count===Object.keys(p.providers).length && p.pending_provider_count===Object.keys(p.pending_providers).length && p.target_count===1);
    add(name+".project_edges",p.project_import_edges===Object.values(p.graph).reduce((n,es)=>n+es.filter(x=>x.startsWith("P196.")).length,0));
    const target=p.targets[0];
    add(name+".target_source",eq(target.source,selected.source.pin));
    add(name+".target_full",eq(target.audit,selected.full.pin));
    add(name+".target_imported",eq(target.imported_audit,selected.imported.pin));
    add(name+".target_contracts",eq(target.contracts,selected.contracts.pin));
    add(name+".target_source_only",target.object===null && target.status==="SOURCE_ONLY_UNCOMPILED");
    add(name+".imports_actual",eq(target.imports,[...selected.source.body.matchAll(/^import ([^\n]+)$/gm)].map(m=>m[1])));
    add(name+".no_execution",p.native_actions===0 && p.provider_replays===0 && p.object_acquisitions===0 && p.ref_actions===0);
  }
  const CP=JSON.parse(I.selected.core.plan.body),TP=JSON.parse(I.selected.consumer.plan.body);
  add("core.exact_minimal_counts",eq([CP.provider_count,CP.pending_provider_count,CP.node_count,CP.project_import_edges],[125,2,128,197]));
  add("consumer.exact_minimal_counts",eq([TP.provider_count,TP.pending_provider_count,TP.node_count,TP.project_import_edges],[153,26,180,282]));
  add("consumer.all_originals_retained",eq(Object.keys(TP.providers).sort(),Object.keys(parent.providers).sort()));
  add("core.two_pending_only",eq(Object.keys(CP.pending_providers).sort(),["P196.Direct196Overflow.BOneSevenSevenEightNineSixthBound","P196.Direct196Overflow.BTenNonFourteenThirdLate"].sort()));
  const inv=JSON.parse(I.inverse.body),old=I.parent.source.body;
  const inner=decl(sources.consumer,inv.inner.new_name).replace("def "+inv.inner.new_name,"def "+inv.inner.old_name);
  const suffix=inv.inner.appended_suffix.trimEnd();
  add("same.inner_exact_suffix",inner.endsWith(suffix));
  add("same.inner_complete_inverse",inner.slice(0,-suffix.length).trimEnd()===decl(old,inv.inner.old_name));
  const outer=decl(sources.consumer,inv.outer.new_name).replace("def "+inv.outer.new_name,"def "+inv.outer.old_name).replaceAll(inv.inner.new_name,inv.inner.old_name);
  add("same.outer_complete_inverse",outer===decl(old,inv.outer.old_name));
  const newActual=decl(sources.consumer,"actual_five_nine_ten_fifteen_nine_nine_neutral_cone_growing").split(" :=")[0];
  const oldActual=decl(old,"actual_five_nine_ten_fifteen_nine_nine_neutral_cone_pruned").split(" :=")[0];
  const binder=h=>h.slice(h.indexOf("\n")+1,h.lastIndexOf(" :\n"));
  add("same.public_caller_literal",binder(newActual)===binder(oldActual));
  const refinement=decl(sources.consumer,"refine_parent");
  add("same.diagonal_uses_old_witness",refinement.includes("(t-1) n a (columnSum e n 6) e (by omega) canE abit"));
  add("same.diagonal_uses_old_pruned",refinement.includes("obtain ⟨same,oneNine⟩ := pruned cOne") && refinement.includes("simpa only [← same] using source7"));
  add("same.a1_value_from_old_clause",refinement.includes("have nine := oneNine aOne"));
  add("same.no_previous_columns_reselection",!sources.consumer.includes("previous_columns") && !sources.consumer.includes("actual_head_one_growing_predecessor"));
  add("same.only_original_actual_parent_call",sources.consumer.includes("(actual_five_nine_ten_fifteen_nine_nine_neutral_cone_pruned t n d room can head)"));
  const coreC=JSON.parse(I.selected.core.contracts.body),body=coreC.definitions[0].body;
  add("core.same_source_clock",body.includes("Canonical (orbit 196 (t-1)) e K") && body.includes("100≤t-1"));
  add("core.same_full_map",body.includes("(∀ i,i<n → nextColumns (columnSum e K) K i=columnSum d n i)"));
  add("core.width_identity",body.includes("28≤K ∧ K+1=n") && body.includes("101≤t ∧ 29≤n"));
  add("core.seven_source",body.includes("[10,6+9*p,1+9*h,7+9*r,2+5*a+9*s,7+9*z,v-7+9*k]"));
  add("core.raw_tail",body.includes("SevenColumn.OverflowTail [7,7,8,9+5*a,9+5*a,v]"));
  const lows=["1","p","h","r","s","z","k"],fars=["p","h","r","s","z","k","f"];
  for(let i=1;i<=7;i++) {
    add("core.low"+i,body.includes("carry (columnSum e K) "+i+"="+lows[i-1]));
    add("core.far"+i,body.includes("carry (columnSum e K) (K-"+i+")="+fars[i-1]));
    add("core.cut"+i,body.includes("actualState K (columnSum e K) "+i+"="));
  }
  add("core.final_true_terminal",body.includes("k=(v-7+9*k+f)/10") && sources.core.includes("(folded_carry_transition q K 6 (by omega) ad.2.2.2.1).2"));
  add("core.free_final_bit",body.includes("f<2") && !/f=0|f=1|f=k/.test(body));
  add("core.accepted_cap",sources.core.includes("HDescendantForwardInvariantExclusions.actual_ten_fifteen_ten_impossible\n        (t-1) K e canE excluded"));
  add("core.existing_lateness",sources.core.includes("BTenNonFourteenThirdLate.actual_ten_nonfourteen_third_late\n    (t-1) K e canE q0"));
  add("core.lateness_before_new_columns",sources.core.indexOf("have sourceWidth : 28≤K")<sources.core.indexOf("growing_actual_interior_balance q K 5"));
  add("core.a0_reuse_once",(sources.core.match(/BOneSevenSevenEightNineSixthBound\.actual_one_seven_seven_eight_nine_growing_history/g)||[]).length===1);
  add("core.a0_sixth_is_nine",sources.core.includes("t n 9 d (by omega) can head0"));
  const balance=calls(sources.core,"growing_actual_interior_balance ").filter(args=>args[0]==="q" && args[1]==="K");
  add("balance.six_applications",balance.length===6);
  const expected=[["q","K","1","1","6","1"],["q","K","2","6","1","p"],["q","K","3","1","7","h"],["q","K","4","7","7","r"],["q","K","5","(2+5*a)","7","s"],["q","K","6","7","(v-7)","z"]];
  balance.forEach((args,i)=>{add("balance."+i+".arity",args.length===17);add("balance."+i+".coordinates",eq(args.slice(0,6),expected[i]));});
  const cuts=calls(sources.core,"reuse1778DiagTen[growing_next_cut] ");
  add("cuts.seven_applications",cuts.length===7);
  cuts.forEach((args,i)=>{add("cut."+i+".arity",args.length===12);add("cut."+i+".coordinates",eq(args.slice(0,5),["q","K",String(i),lows[i],fars[i]]));});
  add("private_alias.module",sources.core.includes("let supplier := "+String.fromCharCode(96)+"P196.Direct196Overflow.BTenEighteenZeroNineReturn"));
  add("private_alias.namespace",sources.core.includes("let space := "+String.fromCharCode(96)+"Direct196Overflow.BTenEighteenZeroNineReturn"));
  const final=decl(sources.core,"actual_one_seven_seven_eight_diagonal_growing").match(/exact ⟨abit,lower,[\s\S]*?⟩$/);
  const ctor=final?final[0].slice("exact ⟨".length,-1).split(",").map(x=>x.trim()):[];
  add("core.constructor_arity",ctor.length===56,{actual:ctor.length});
  const ands=(body.match(/∧/g)||[]).length;
  add("core.predicate_constructor_matches",ands+1+9===ctor.length,{conjunct_count:ands+1,existential_witnesses:9});
  const fixtureResults=[];
  I.fixtures.forEach((x,j)=>{
    const q=[10,6+9*x.p,1+9*x.h,7+9*x.r,2+5*x.a+9*x.s,7+9*x.z,x.v-7+9*x.k];
    const low=[0,1,x.p,x.h,x.r,x.s,x.z,x.k],far=[1,x.p,x.h,x.r,x.s,x.z,x.k,x.f];
    const out=[1+q[0]%10];for(let i=1;i<7;i++)out.push((q[i]+low[i])%10+(q[i-1]+far[i])%10);
    const target=[1,7,7,8,9+5*x.a,9+5*x.a,x.v];
    add("fixture."+j+".bounds",q.every(v=>0<=v&&v<=18)&&x.p+x.h<=1);
    add("fixture."+j+".emissions",eq(out,target));
    add("fixture."+j+".low_carries",q.every((v,i)=>Math.floor((v+low[i])/10)===low[i+1]));
    add("fixture."+j+".reflected_carries",q.every((v,i)=>Math.floor((v+far[i+1])/10)===far[i]));
    add("fixture."+j+".terminal",x.k===Math.floor((x.v-7+9*x.k+x.f)/10));
    fixtureResults.push({parameters:x,source:q,output:out,low,far});
  });
  add("fixtures.a0_a1_and_free_bit",new Set(I.fixtures.map(x=>x.a)).size===2 && new Set(I.fixtures.map(x=>x.f)).size===2);
  add("scope.no_execution",Object.values(I.operations).every(x=>x===0));
  const failures=checks.filter(x=>!x.pass);
  return {schema:"p196-c1-diagonal-growing-author-source-check-v1",status:failures.length?"AUTHOR_CHECK_FINDINGS":"PASS_AUTHOR_SOURCE_CHECK_SOURCE_ONLY_UNCOMPILED",total:checks.length,passed:checks.length-failures.length,failed:failures.length,checks,failures,fixtureResults,fixture_scope:I.fixture_scope,manual_assessments:JSON.parse(I.assessments.body).assessments.length,operations:I.operations};
};

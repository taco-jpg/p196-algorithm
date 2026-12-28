function checkEarlyTen(I,H){
const checks=[...(function checkSourceApi(A,H){
 const checks=[],ck=(id,pass)=>checks.push({id,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 ck("own-count",A.own.length===A.counts.own);ck("called-count",A.called.length===A.counts.called);ck("whole-count",A.whole_sources.length===A.counts.whole_sources);ck("print-count",A.prints.length===A.counts.prints);
 ck("own-names-unique",new Set(A.own.map(r=>r.qualified_name)).size===A.own.length);
 for(const s of A.whole_sources){ck("source:"+s.module,eq(H.pin(s.source_text),s.pin));}
 for(const r of [...A.own,...A.called]){
  const s=A.whole_sources.find(s=>s.pin.git_blob===r.source.git_blob),a=r.span.byte_start??r.span.start_byte,b=r.span.byte_end??r.span.end_byte;
  ck("source-found:"+r.qualified_name,!!s);if(!s)continue;
  ck("full-span:"+r.qualified_name,H.sha256Bytes(H.utf8(s.source_text).slice(a,b))===r.full_pin.sha256);
  ck("full-identity:"+r.qualified_name,eq(H.pin(r.full),r.full_pin));
  ck("type-identity:"+r.qualified_name,eq(H.pin(r.type),r.type_pin));
  ck("body-identity:"+r.qualified_name,eq(H.pin(r.body),r.body_pin));
  ck("whole-decomposition:"+r.qualified_name,r.type+r.separator+r.body===r.full);
 }
 for(const p of A.prints){ck("print-own:"+p.name,A.own.some(r=>r.qualified_name===p.name&&r.module===p.module));ck("print-exact:"+p.name,A.whole_sources.find(s=>s.module===p.module).source_text.includes(p.command+"\n"));}
 for(const mod of new Set(A.own.map(r=>r.module))){
  const s=A.whole_sources.find(s=>s.module===mod);
  ck("no-holes:"+mod,!/\b(?:sorry|admit|native_decide)\b|^\s*axiom\s/m.test(s.source_text));
  ck("autoImplicit:"+mod,s.source_text.includes("set_option autoImplicit false"));
  ck("async:"+mod,s.source_text.includes("set_option Elab.async false"));
 }
 return{schema:"p196-terminal73-incoming-trap-source-api-comparison-v1",count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks};
})(I.api,H).checks],ck=(id,p)=>checks.push({id,pass:!!p}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const A=I.sources[0],B=I.sources[1],P=I.projection;
ck("fifteen-own",I.api.own.length===15);ck("nine-algebra",I.api.own.filter(r=>r.module===A.module).length===9);
ck("six-actual",I.api.own.filter(r=>r.module===B.module).length===6);
for(const s of I.sources){ck("current-source-pin:"+s.module,eq(H.pin(s.source_text),s.pin));ck("no-unsupported-contra:"+s.module,!/\bby_contra\b/.test(s.source_text));ck("uninvoked:"+s.module,s.native_status==="NOT_INVOKED");}
const expected=["step0_173610","step1_1197","step2_3915","step3_9135","step4_0711","phase5_pair_gate","four_chain","four_inlet_gate","eight_inlet_gate"];
ck("algebra-names",eq(I.api.own.filter(r=>r.module===A.module).map(r=>r.name),expected));
const type=n=>I.api.own.find(r=>r.name===n).type;
ck("step0-exact-type",type("step0_173610").includes("step 0 [17,3,6,10,x] c=[11,9,7,(x+1)%10+(x+c)/10]"));
ck("step1-exact-type",type("step1_1197").includes("step 1 [11,9,7,z] c=[3,9,15+(z+c)/10,z%10+(z+c)%10]"));
ck("step2-exact-type",type("step2_3915").includes("[9,13,5+s,(y+1)%10+5+s+(y+c)/10]"));
ck("step3-exact-type",type("step3_9135").includes("[0,7,11+2*s+(r+c)/10,r%10+(r+c)%10]"));
ck("step4-exact-type",type("step4_0711").includes("[7,9+2*s+g,(v+1)%10+1+2*s+g+(v+c)/10]"));
const direct=type("caps_base_173610_low_fifth_profile"),next=type("caps_next_base_173610_low_fifth_profile");
for(const [label,t] of [["base",direct],["next",next]]){
 ck(label+":same-caps",t.includes("(hc : capsB width rows=true)"));
 ck(label+":allowed-base",t.includes("(hb : base=0 ∨ base=80 ∨ base=160)"));
 ck(label+":width-five",t.includes("(hw : 5≤width)"));
 ck(label+":fifth-low",t.includes("(hx : x≤8)"));
 ck(label+":first-zero",t.includes("3=0 ∧"));
 ck(label+":four-one",/x=4 → highCarryAt[\s\S]+4=1/.test(t));
 ck(label+":eight-zero",/x=8 → highCarryAt[\s\S]+4=0/.test(t));
}
ck("actual-next-base-separate",next.includes("rows.getD ((base+80)%240)")&&next.includes("rows.getD (nextBase base+1)"));
ck("no-row-identification",!direct.includes("rows.getD base []=rows.getD"));
ck("phase5-cut-width-two",type("caps_phase5_nine_cut2").includes("(hw : 2≤width)"));
ck("phase5-lower-width-three",type("caps_phase5_nine_third_lower").includes("(hw : 3≤width)"));
ck("phase5-lower-no-added-n-bound",!type("caps_phase5_nine_third_lower").includes("n≤18"));
ck("phase5-lower-nine",type("caps_phase5_nine_third_lower").endsWith(": 9≤n"));
ck("five-distinct-inlets",I.trace.phases.length===5&&new Set(I.trace.phases.map(p=>p.inlet)).size===5);
ck("depth-plan",eq(I.trace.phases.map(p=>[p.phase,p.source_depth,p.target_depth]),[[0,5,4],[1,4,4],[2,4,4],[3,4,4],[4,4,3]]));
ck("actual-cut4-witness",B.source_text.includes("c1,c1_actual,e1"));
ck("actual-cut3-recurrence",B.source_text.includes("have rec1 := highCarryAt_eq")&&B.source_text.includes("refine ⟨rec1.trans s0,?_,?_⟩"));
ck("nine-lower-uses-same-prefix",B.source_text.includes("have nine : (rows.getD (base+5) []).take 3=[7,9,n]"));
ck("eight-gate-uses-actual-cut",B.source_text.includes("c1_actual.symm.trans (eight_inlet_gate"));
ck("four-gate-uses-actual-cut",B.source_text.includes("c1_actual.symm.trans (four_inlet_gate"));
ck("early-originals-thirty-exact",eq(P.accepted_rows,I.old_projection.accepted_rows));
ck("2-30-32-13",eq(P.counts,{new_sources:2,accepted_imports:30,total_modules:32,prints:13}));
ck("first-algebra-1-6-7-9",eq(P.first_algebra_only.counts,{new_sources:1,accepted_imports:6,total_modules:7,prints:9}));
const done=new Set(),selected=new Set([...P.accepted_rows.map(r=>r.module),...I.sources.map(s=>s.module)]);
for(const m of P.dependency_order){ck("selected:"+m,selected.has(m));for(const d of P.complete_import_map[m])ck("import-before:"+m+"->"+d,d==="Std"||done.has(d));done.add(m);}
ck("all32-complete",done.size===32&&selected.size===32);
for(const s of I.sources)ck("physical-imports:"+s.module,eq([...s.source_text.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),P.complete_import_map[s.module]));
ck("no-held-or-unneeded-early-repair",!P.dependency_order.some(m=>/Terminal73TwoCell|Terminal73ThreeCell|WholeSuffix|SixElevenFifth|SixElevenFourteen|FourReturnRefined/.test(m)));
ck("source-only-operations",P.qualification.new_source_invocations===0&&P.qualification.physical_queries===0&&P.qualification.original_endpoint_requests===0);
const V=I.prepublication;ck("portability-before-pin",eq(H.pin(V.before.source_text),V.before.pin));ck("portability-after-pin",eq(H.pin(V.after.source_text),V.after.pin));ck("portability-forward",V.before.source_text.replace(V.delta.before,V.delta.after)===V.after.source_text);ck("portability-inverse",V.after.source_text.replace(V.delta.after,V.delta.before)===V.before.source_text);
ck("issue-scope-owned",I.ownership.issue_comment===8131659060&&I.ownership.comment_readback_exact===true);
return {schema:"p196-terminal0-six-ten-fifth-static-comparison-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks,operations:{native:0,physical:0,query:0}};
}
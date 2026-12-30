function checkEarlyRepair(X,H) {
 const C=(function checkEarlyPacket(X,H) {
 const A=X.api,P=X.projection,O=X.baseline,R=X.runtimeBaseline;
 const result=(function checkSourceApi(A,H){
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
})(A,H), checks=result.checks.slice();
 const ck=(id,pass)=>checks.push({id,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 ck("fixed-counts",eq(A.counts,{own:21,called:21,whole_sources:11,prints:16}));
 ck("fixed-native-counts",eq(P.counts,{new:2,accepted_imports:30,total:32,prints:16}));
 ck("algebra-native-counts",eq(P.first_algebra_only.counts,{new:1,accepted_imports:6,total:7,prints:10}));
 ck("old28-rows-byte-structural",eq(P.accepted_rows.slice(0,28),R.accepted_rows));
 ck("old28-history-retained",eq(P.history.unchanged_old28_rows,R.accepted_rows));
 ck("old-author-metadata-retained",eq(P.history.unchanged_author_existing_originals,O.existing_originals));
 ck("selected-thirty-unique",new Set(P.accepted_rows.map(r=>r.module)).size===30);
 ck("order-thirty-two-unique",new Set(P.dependency_order).size===32);
 const positions=new Map(P.dependency_order.map((m,i)=>[m,i]));
 for(const m of P.dependency_order) {
  ck("graph-record:"+m,Array.isArray(P.complete_import_map[m]));
  for(const d of P.complete_import_map[m]) ck("dependency-order:"+m+"<-"+d,d==="Std"||positions.has(d)&&positions.get(d)<positions.get(m));
 }
 for(const s of A.whole_sources.filter(s=>A.own.some(r=>r.module===s.module))) {
  ck("own-imports:"+s.module,eq(Array.from(s.source_text.matchAll(/^import (\S+)$/gm),m=>m[1]),P.complete_import_map[s.module]));
  ck("source-pin:"+s.module,eq(s.pin,P.subjects.find(r=>r.module===s.module).source));
  ck("source-uninvoked:"+s.module,s.native_status==="NOT_INVOKED");
  ck("no-by-contra:"+s.module,!/\bby_contra\b/.test(s.source_text));
  ck("fixed-heartbeats:"+s.module,s.source_text.includes("set_option maxHeartbeats 8000000"));
  ck("fixed-recursion:"+s.module,s.source_text.includes("set_option maxRecDepth 10000"));
  ck("all-own-declarations:"+s.module,eq(Array.from(s.source_text.matchAll(/^(?:private )?(?:def|theorem) ([A-Za-z0-9_']+)/gm),m=>m[1]),A.own.filter(r=>r.module===s.module).map(r=>r.name)));
  ck("all-print-lines:"+s.module,eq(Array.from(s.source_text.matchAll(/^#print axioms ([^\n]+)$/gm),m=>m[0]),A.prints.filter(p=>p.module===s.module).map(p=>p.command)));
 }
 const rows=P.accepted_rows,selected=new Set(P.subjects.map(r=>r.module));
 for(const r of rows) {
  ck("accepted-not-selected:"+r.module,!selected.has(r.module));
  ck("accepted-in-order:"+r.module,positions.has(r.module));
  const stat=X.reusePaths.find(s=>s.module===r.module);
  ck("existing-verified-path-available:"+r.module,stat&&stat.recorded_path_exists&&stat.recorded_path_bytes===r.object.bytes);
 }
 for(const s of A.whole_sources.filter(s=>!selected.has(s.module))) {
  const r=rows.find(r=>r.module===s.module);
  ck("direct-source-matches-original:"+s.module,!!r&&(r.source?.sha256??r.source_sha256)===s.pin.sha256);
 }
 const names=["caps_phase5_fourteen_cuts","caps_phase5_fourteen_third_lower","caps_base_173611_fifth_cover","caps_next_base_173611_fifth_cover","caps_next_base_173611_high_fifth","caps_next_base_173611_nine_eighteen"];
 for(const n of names) {
  const r=A.own.find(r=>r.name===n);
  ck("same-caps:"+n,r.type.includes("(width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)"));
  ck("same-base:"+n,r.type.includes("(base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)"));
 }
 const byName=n=>A.own.find(r=>r.name===n);
 for(const n of names.slice(2)) ck("width-five:"+n,byName(n).type.includes("(hw : 5≤width)"));
 ck("next-base-wrapper",byName("caps_next_base_173611_fifth_cover").body.includes("(nextBase base)\n    (nextBase_allowed base hb) hw x hx hentry"));
 ck("next-base-formula",byName("caps_next_base_173611_fifth_cover").type.includes("((base+80)%240)"));
 ck("six-value-conclusion",byName("caps_base_173611_fifth_cover").type.endsWith("x=0 ∨ x=1 ∨ x=5 ∨ x=9 ∨ x=10 ∨ x=14"));
 ck("separate-depth-three-cuts",byName("caps_phase5_fourteen_third_lower").body.includes("highCarryAt")&&byName("caps_phase5_fourteen_third_lower").body.includes("c5_actual.symm")&&byName("caps_phase5_fourteen_third_lower").body.includes("c6_actual.symm"));
 ck("typed-getD-beta-normalization",byName("caps_phase5_fourteen_third_lower").body.includes("have h : ((rows.getD (base+5) []).take 3).getD 2 0=w"));
 ck("no-row-identification",!A.own.some(r=>r.type.includes("rows.getD base []=rows.getD")));
 ck("normalization-definition-header",A.called.find(r=>r.name==="norm").type==="def norm : List Nat → Nat → List Nat × Nat");
 ck("head-data-structure-separator",A.called.find(r=>r.name==="HeadData").separator===" where\n");
 ck("no-held-manager-modules",!P.dependency_order.some(m=>/Terminal73TwoCell|Terminal73ThreeCell/.test(m)));
 ck("no-held-outgoing-actual",!P.dependency_order.some(m=>/Terminal73WholeSuffix|Terminal76BoundaryActual|Terminal77FourReturn/.test(m)));
 ck("no-native-action",P.qualifications.new_source_invocations===0&&P.qualifications.accepted_source_compiles===0&&P.qualifications.original_endpoint_requests===0);
 return {schema:"p196-terminal0-six-eleven-fifth-static-comparison-v1",count:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass),checks};
})(X,H),ck=(id,pass)=>C.checks.push({id,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const I=X.inverse,O=X.oldApi,A=X.api;let rebuilt=I.after_full;
 for(const e of [...I.edits].reverse()){ck("unique-after:"+e.after_start_byte,rebuilt.split(e.after).length===2);rebuilt=rebuilt.replace(e.after,e.before);}
 ck("whole-inverse",rebuilt===I.before_full);ck("old-pin",eq(H.pin(I.before_full),I.before));ck("new-pin",eq(H.pin(I.after_full),I.after));ck("two-regions",I.edits.length===2);
 for(const old of O.own){const now=A.own.find(r=>r.module===old.module&&r.name===old.name);ck("type-unchanged:"+old.qualified_name,now.type===old.type);if(!["step3_9137","fourteen_pair_cuts"].includes(old.name))ck("body-unchanged:"+old.qualified_name,now.full===old.full);}
 ck("all-called-exact",eq(A.called,O.called));ck("all-prints-exact",eq(A.prints,O.prints));
 ck("original-stdout",H.pin(X.stdout).git_blob==="016413d1a13ce55a23c3842cd899264f025bf1d2");
 ck("actual-source-unchanged",A.whole_sources.find(s=>s.module.endsWith(".Terminal0SixElevenFifth")).pin.git_blob==="af503abace3e5a15770bfea2957b48055e139605");
 ck("observed-normalization-repair",I.after_full.includes("rw [low,Nat.add_zero,h0,h1,h2]\n  simp only [Nat.add_zero]"));
 ck("explicit-quotient-repair",I.after_full.includes("have uq : u/10=1 := by omega\n      have usq : (u+s)/10=1 := by omega"));
 return{schema:"p196-early-six-eleven-fifth-repair-comparison-v1",count:C.checks.length,passed:C.checks.filter(c=>c.pass).length,failed:C.checks.filter(c=>!c.pass),checks:C.checks};
}

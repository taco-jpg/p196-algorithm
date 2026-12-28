function checkFifthFourDirect(input,H) {
 const checks=[]; const ck=(id,pass,detail)=>checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const api=input.api, sources=api.whole_sources, byPin=new Map(sources.map(s=>[s.pin.git_blob,s]));
 const hist=new Set(["cc499f38a8711a6da451a3efbb545614a1786273","6a65f7f46892fa4d395e2ba998f3afd74e4b9636"]);
 for(const s of sources){
  ck("source-pin:"+s.pin.git_blob,eq(H.pin(s.source_text),s.pin));
  const suffix=s.module.replaceAll(".","/")+(hist.has(s.pin.git_blob)?"_SOURCE01.lean.txt":".lean.txt");
  ck("source-path:"+s.pin.git_blob,s.path.endsWith(suffix));
 }
 for(const [role,rs] of [["own",api.own],["retained",api.retained_wrappers],["called",api.called]])for(const r of rs){
  const id=role+":"+r.module+":"+r.name,s=byPin.get(r.source.git_blob);
  ck(id+":source",!!s&&eq(s.pin,r.source)); ck(id+":path",!!s&&r.source_file===s.path);
  ck(id+":reconstruct",r.type+r.separator+r.body===r.full);
  for(const f of ["full","type","body"])ck(id+":"+f+"-pin",eq(H.pin(r[f]),r[f+"_pin"]));
  const sp=r.span,bs=sp.byte_start??sp.start_byte,be=sp.byte_end??sp.end_byte;
  const bytes=H.utf8(s.source_text);
  ck(id+":span-range",Number.isInteger(bs)&&Number.isInteger(be)&&0<=bs&&bs<be&&be<=bytes.length);
  ck(id+":span-bytes",eq(Array.from(bytes.slice(bs,be)),Array.from(H.utf8(r.full))));
  if(sp.char_start!==undefined)ck(id+":span-chars",s.source_text.slice(sp.char_start,sp.char_end)===r.full);
  ck(id+":name",r.name.startsWith("anonymous_instance_")?/\\binstance\\b/.test(r.full):new RegExp("\\b(?:theorem|def|structure|inductive)\\s+"+r.name+"\\b").test(r.full));
 }
 ck("counts",eq(api.counts,{own:8,retained_wrappers:10,called:24,whole_sources:16,prints:6}));
 const old=input.old_records;
 for(const e of api.extraction){
  const o=old.find(r=>r.name===e.name&&r.source.git_blob===e.old_source.git_blob);
  const n=api.own.find(r=>r.name===e.name&&r.source.git_blob===e.new_source.git_blob);
  ck("extraction:"+e.name+":old-new",!!o&&!!n);
  ck("extraction:"+e.name+":whole",!!o&&!!n&&o.full===n.full&&e.full===o.full);
  ck("extraction:"+e.name+":signature",!!o&&!!n&&o.type+o.separator===n.type+n.separator);
  ck("extraction:"+e.name+":body",!!o&&!!n&&o.body===n.body);
  ck("extraction:"+e.name+":spans",eq(e.old_span,o.span)&&eq(e.new_span,n.span));
  ck("extraction:"+e.name+":pin",eq(H.pin(e.full),e.full_pin));
 }
 for(const n of api.retained_wrappers){
  const o=old.find(r=>r.module===n.module&&r.name===n.name);
  ck("retained:"+n.name+":whole",!!o&&o.full===n.full);
  ck("retained:"+n.name+":signature",!!o&&o.type+o.separator===n.type+n.separator);
  ck("retained:"+n.name+":body",!!o&&o.body===n.body);
 }
 const printLines=s=>s.split("\n").filter(l=>l.startsWith("#print axioms "));
 const optionLines=s=>s.split("\n").filter(l=>l.startsWith("set_option "));
 for(const [label,v] of input.inverses){
  ck(label+":old-pin",eq(H.pin(v.old.text),v.old.pin));
  ck(label+":current-pin",eq(H.pin(v.current.text),v.current.pin));
  let f=v.old.text;for(let i=0;i<v.operations.length;i++){const op=v.operations[i];ck(label+":forward-unique:"+i,f.split(op.old).length===2);f=f.replace(op.old,op.new);}
  ck(label+":forward-whole",f===v.current.text);
  let r=v.current.text;for(let i=0;i<v.reverse_operations.length;i++){const op=v.reverse_operations[i];ck(label+":reverse-unique:"+i,r.split(op.old).length===2);r=r.replace(op.old,op.new);}
  ck(label+":reverse-whole",r===v.old.text);
  ck(label+":prints",eq(printLines(v.old.text),printLines(v.current.text)));
  ck(label+":options",eq(optionLines(v.old.text),optionLines(v.current.text)));
  ck(label+":two-operations",v.operations.length===2&&v.reverse_operations.length===2);
 }
 const sub=input.subjects, imports=s=>s.split("\n").filter(l=>l.startsWith("import "));
 ck("arith-import",eq(imports(sub[0].text),["import Std"]));
 ck("transport-import",eq(imports(sub[1].text),["import P196.W20ScalarT240.Terminal76BoundaryAlgebra"]));
 ck("actual-imports",eq(imports(sub[2].text),["import P196.W20ScalarT240.Terminal76ThreeFourSixthTransport","import P196.W20ScalarT240.Terminal76FourLateSixthArithmetic","import P196.W20ScalarT240.Terminal77FourEightDirect"]));
 for(const s of sub){
  ck("subject:"+s.module+":pin",eq(H.pin(s.text),s.pin));
  ck("subject:"+s.module+":no-admission",!/(^|\n)\s*(axiom|sorry|admit)\b|\b(sorryAx|native_decide|unsafe)\b/.test(s.text));
  ck("subject:"+s.module+":prints",eq(printLines(s.text),api.prints.filter(p=>p.module===s.module).map(p=>p.command)));
 }
 const actual=sub[2].text;
 const required=[
  "let a := highCarryAt (rows.getD (base+76) []) (scalarCarry (base+76)) 6",
  "let b := highCarryAt (rows.getD (base+77) []) (scalarCarry (base+77)) 5",
  "let c := highCarryAt (rows.getD (base+78) []) (scalarCarry (base+78)) 5",
  "let e := highCarryAt (rows.getD (base+79) []) (scalarCarry (base+79)) 5",
  "let t := w%10+4+(w+a)/10","let u := t%10+(t+b)%10","let v := (u+1)%10+6+(u+c)/10",
  "Terminal77FourEightDirect.caps_phase77_3248_direct_cuts",
  "have qt : (t+b)/10=0","have qv : (v+e)/10=0",
  "exact h.symm.trans cuts.1","exact h.symm.trans cuts.2.1",
  "step76_three_four 4 w a (Or.inr rfl) wb f76.1",
  "step77_seven_eight_fifth 8 t b (Or.inr rfl) tb f77.1",
  "step78_fifteen_sixteen_fifth 16 u c (Or.inr rfl) ub f78.1",
  "LatePrefixBoundary.caps_phase79_partial_edge",
  "exact four_late_sixth w a b c e t u v",
  "wb f76.1 f77.1 f78.1 eb rfl qt rfl rfl qv",
  "take_succ_getD (rows.getD (base+76) []) 5 (by omega)"
 ];
 required.forEach((x,i)=>ck("actual-binding:"+i,actual.includes(x),x));
 ck("actual-no-held-names",!/LowFourthProfile|Terminal77FourReturnRefined|Terminal73WholeSuffix|Terminal73WholeIncoming/.test(imports(actual).join("\n")));
 for(const name of ["caps_phase76_12044_sixth_literal","caps_phase76_12044_sixth_cover"]){
  const r=api.own.find(r=>r.name===name);
  ck(name+":same-caps",r.type.includes("(hc : capsB width rows=true)")&&r.type.includes("(hb : base=0 ∨ base=80 ∨ base=160)")&&r.type.includes("(hw : 6≤width)"));
 }
 const cover=api.own.find(r=>r.name==="caps_phase76_12044_sixth_cover");
 ck("endpoint-take5",cover.type.includes(".take 5=[1,2,0,4,4]"));
 ck("endpoint-exact-three",cover.type.includes("getD 5 0=0 ∨")&&cover.type.includes("getD 5 0=1 ∨")&&cover.type.includes("getD 5 0=10"));
 const er=input.eight_receipt, br=input.boundary_result;
 ck("eight-source-binding",er.source_git_blob==="e8df0db1e23bd607e9fbc300f029c5ba0af21a65");
 ck("eight-original-pass",er.status==="PASS"&&er.exit_code===0&&er.original_invocations===1);
 ck("boundary-source-binding",br.source.git_blob==="3ad6a9a970c2d1efa4d80bacff92ecf5b22bf661");
 ck("boundary-original-pass",br.status==="PASS"&&br.returncode===0&&br.compiler_invocations===1&&br.standard_axioms_only===true);
 ck("native-status-scope",input.status.new_subjects==="NOT_INVOKED"&&input.status.old_core==="PENDING_NO_ACCEPTED_ORIGINAL_LOCATED"&&input.status.wrappers==="SOURCE_ONLY_EXCLUDED_FROM_NATIVE_REQUEST");
 return {schema:"P196_FIFTH_FOUR_DIRECT_STATIC_COMPARISON_V1",checks,pass:checks.filter(x=>x.pass).length,fail:checks.filter(x=>!x.pass).length,source_only:true,no_native_or_predicate_invocation:true};
}

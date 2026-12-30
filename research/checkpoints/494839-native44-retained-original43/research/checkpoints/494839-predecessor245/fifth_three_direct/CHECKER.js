function checkFifthThreeDirect(input,H) {
 const checks=[]; const ck=(id,pass,detail)=>checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const api=input.api, sources=api.whole_sources, byPin=new Map(sources.map(s=>[s.pin.git_blob,s]));
 const hist=new Map([["0421b570bce8167507700e79e29e9eb0fb2da91a","_SOURCE02.lean.txt"],["6a65f7f46892fa4d395e2ba998f3afd74e4b9636","_SOURCE01.lean.txt"],["9f79923017f96ed97efa4fbaa3874d7f624e14ae","_SOURCE01.lean.txt"],["ab33883d0e43a49db54ec323d9406d6441271c10","_SOURCE01.lean.txt"]]);
 for(const s of sources){
  ck("source-pin:"+s.pin.git_blob,eq(H.pin(s.source_text),s.pin));
  const suffix=s.module.replaceAll(".","/")+(hist.get(s.pin.git_blob)||".lean.txt");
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
 ck("counts",eq(api.counts,{own:11,retained_wrappers:5,called:27,whole_sources:18,prints:9}));
 const old=input.old_records,e=api.extraction[0],o=old.find(r=>r.name===e.name),n=api.own.find(r=>r.name===e.name);
 ck("extraction:full",o.full===n.full&&e.full===o.full);
 ck("extraction:signature",o.type+o.separator===n.type+n.separator);
 ck("extraction:body",o.body===n.body);
 ck("extraction:spans",eq(e.old_span,o.span)&&eq(e.new_span,n.span));
 for(const r of api.retained_wrappers){
  const p=old.find(x=>x.module===r.module&&x.name===r.name);
  ck("retained:"+r.name+":full",p.full===r.full);
  ck("retained:"+r.name+":signature",p.type+p.separator===r.type+r.separator);
  ck("retained:"+r.name+":body",p.body===r.body);
 }
 const printLines=s=>s.split("\n").filter(l=>l.startsWith("#print axioms "));
 const optionLines=s=>s.split("\n").filter(l=>l.startsWith("set_option "));
 const inv=input.inverse;
 let f=inv.old.text;
 for(let i=0;i<inv.operations.length;i++){const op=inv.operations[i];ck("core-forward-unique:"+i,f.split(op.old).length===2);f=f.replace(op.old,op.new);}
 ck("core-forward-whole",f===inv.current.text);
 let r=inv.current.text;
 for(let i=0;i<inv.reverse_operations.length;i++){const op=inv.reverse_operations[i];ck("core-reverse-unique:"+i,r.split(op.old).length===2);r=r.replace(op.old,op.new);}
 ck("core-reverse-whole",r===inv.old.text);
 ck("core-old-pin",eq(H.pin(inv.old.text),inv.old.pin));
 ck("core-current-pin",eq(H.pin(inv.current.text),inv.current.pin));
 ck("core-print-preservation",eq(printLines(inv.old.text),printLines(inv.current.text)));
 ck("core-option-preservation",eq(optionLines(inv.old.text),optionLines(inv.current.text)));
 const adapt=input.adaptation;
 f=adapt.old.text;
 for(let i=0;i<adapt.operations.length;i++){const op=adapt.operations[i];ck("adapt-count:"+i,f.split(op.old).length-1===op.occurrences);f=f.split(op.old).join(op.new);}
 ck("adapt-forward-whole",f===adapt.current.text);
 r=adapt.current.text;
 for(const op of [...adapt.operations].reverse())r=r.split(op.new).join(op.old);
 ck("adapt-reverse-whole",r===adapt.old.text);
 const subjects=input.subjects,imports=s=>s.split("\n").filter(l=>l.startsWith("import ")).map(l=>l.slice(7));
 for(const s of subjects){
  ck("subject:"+s.module+":pin",eq(H.pin(s.text),s.pin));
  ck("subject:"+s.module+":clean",!/(^|\n)\s*(axiom|sorry|admit)\b|\b(sorryAx|native_decide|unsafe)\b/.test(s.text));
  ck("subject:"+s.module+":prints",eq(printLines(s.text),api.prints.filter(p=>p.module===s.module).map(p=>p.command)));
 }
 ck("arithmetic-import",eq(imports(subjects[0].text),["Std"]));
 ck("seven-imports",eq(imports(subjects[1].text),["P196.W20ScalarT240.Terminal76BoundaryAlgebra","P196.W20ScalarT240.Terminal0SixFourthReturn","P196.W20ScalarT240.LatePrefixBoundary","P196.W20ScalarT240.LatePrefixTransport","P196.W20ScalarT240.ColumnNormalization"]));
 ck("actual-imports",eq(imports(subjects[2].text),["P196.W20ScalarT240.Terminal76ThreeFourSixthTransport","P196.W20ScalarT240.Terminal76ThreeLateSixthArithmetic","P196.W20ScalarT240.Terminal77FourSevenDirect"]));
 const seven=subjects[1].text,actual=subjects[2].text;
 const sevenBindings=[
 "step 77 [3,2,4,7] a=[7,4,8,14+a]",
 "step 78 [7,4,8,14+a] b=[8,11,12,13+a]",
 "step 79 [8,11,12,13+a] e=[17,3,6,7+2*a+e]",
 "(hw : 4≤width)","highCarryAt (rows.getD (base+77) []) (scalarCarry (base+77)) 4=1",
 "highCarryAt (rows.getD (base+79) []) (scalarCarry (base+79)) 4=1",
 "(rows.getD ((base+80)%240) []).take 4=[17,3,6,10]",
 "Terminal0SixFourthReturn.caps_next_base_1736_fourth_cover_refined",
 "width rows hc base hb hw (7+2*a+e) (by omega) next",
 "have selected := seven_return_gate a e ab eb cover"
 ];
 sevenBindings.forEach((x,i)=>ck("seven-binding:"+i,seven.includes(x),x));
 const actualBindings=[
 "let a := highCarryAt (rows.getD (base+76) []) (scalarCarry (base+76)) 6",
 "let b := highCarryAt (rows.getD (base+77) []) (scalarCarry (base+77)) 5",
 "let c := highCarryAt (rows.getD (base+78) []) (scalarCarry (base+78)) 5",
 "let e := highCarryAt (rows.getD (base+79) []) (scalarCarry (base+79)) 5",
 "let t := w%10+3+(w+a)/10","let u := t%10+(t+b)%10","let v := (u+1)%10+5+(u+c)/10",
 "Terminal77FourSevenDirect.caps_phase77_3247_direct_cuts",
 "have qt : (t+b)/10=1","have qv : (v+e)/10=1",
 "exact h.symm.trans cuts.1","exact h.symm.trans cuts.2.1",
 "step76_three_four 3 w a (Or.inl rfl) wb f76.1",
 "step77_seven_eight_fifth 7 t b (Or.inl rfl) tb f77.1",
 "step78_fifteen_sixteen_fifth 15 u c (Or.inl rfl) ub f78.1",
 "exact three_late_sixth w a b c e t u v",
 "exact three_late_sixth w a b c e t u v wb ab bb cb eb et qt eu ev qv",
 "take_succ_getD (rows.getD (base+76) []) 5 (by omega)"
 ];
 actualBindings.forEach((x,i)=>ck("actual-binding:"+i,actual.includes(x),x));
 for(const name of ["caps_phase76_12043_sixth_literal","caps_phase76_12043_sixth_cover"]){
  const d=api.own.find(r=>r.name===name);
  ck(name+":same-caps",d.type.includes("(hc : capsB width rows=true)")&&d.type.includes("(hb : base=0 ∨ base=80 ∨ base=160)")&&d.type.includes("(hw : 6≤width)"));
 }
 const end=api.own.find(r=>r.name==="caps_phase76_12043_sixth_cover");
 ck("cover-take5",end.type.includes(".take 5=[1,2,0,4,3]"));
 ck("cover-values",["getD 5 0=8 ∨","getD 5 0=9 ∨","getD 5 0=17 ∨","getD 5 0=18"].every(x=>end.type.includes(x)));
 const pi=input.profile_inverse;
 let pf=pi.old.text;
 for(let i=0;i<pi.operations.length;i++){const op=pi.operations[i];ck("profile-forward-unique:"+i,pf.split(op.old).length===2);pf=pf.replace(op.old,op.new);}
 ck("profile-forward-whole",pf===pi.current.text);
 let pr=pi.current.text;
 for(let i=0;i<pi.reverse_operations.length;i++){const op=pi.reverse_operations[i];ck("profile-reverse-unique:"+i,pr.split(op.old).length===2);pr=pr.replace(op.old,op.new);}
 ck("profile-reverse-whole",pr===pi.old.text);
 ck("profile-current-binding",eq(pi.current.pin,subjects[2].pin)&&pi.current.text===subjects[2].text);
 for(const name of ["caps_phase76_12043_sixth_literal","caps_phase76_12043_sixth_cover"]){
  const p=input.old_actual_api.own.find(r=>r.name===name),c=api.own.find(r=>r.name===name);
  ck("profile-preserved-type:"+name,p.type+p.separator===c.type+c.separator);
 }
 ck("profile-preserved-cover-body",input.old_actual_api.own.find(r=>r.name==="caps_phase76_12043_sixth_cover").full===api.own.find(r=>r.name==="caps_phase76_12043_sixth_cover").full);
 const profile=api.own.find(r=>r.name==="caps_phase76_12043_late_profile");
 const fields=[
 "a=highCarryAt (rows.getD (base+76) []) (scalarCarry (base+76)) 6",
 "b=highCarryAt (rows.getD (base+77) []) (scalarCarry (base+77)) 5",
 "c=highCarryAt (rows.getD (base+78) []) (scalarCarry (base+78)) 5",
 "e=highCarryAt (rows.getD (base+79) []) (scalarCarry (base+79)) 5",
 "a≤1 ∧ b≤1 ∧ c≤1 ∧ e≤1","w≤18 ∧ t≤18 ∧ u≤18 ∧ v≤18",
 "t=w%10+3+(w+a)/10 ∧ (t+b)/10=1",
 "u=t%10+(t+b)%10 ∧ v=(u+1)%10+5+(u+c)/10 ∧ (v+e)/10=1",
 "(rows.getD ((base+80)%240) []).take 5=step 79 [8,11,12,14,v] e"
 ];
 fields.forEach((x,i)=>ck("profile-field:"+i,profile.type.includes(x),x));
 const early=input.early_native;
 ck("early-original-source",early.source.git_blob==="868a2c70b5055f36372f1c00dc51ffc1fea19e29");
 ck("early-original-pass",early.status==="PASS"&&early.returncode===0&&early.compiler_invocations===1&&early.standard_axioms_only===true);
 ck("transport-separate-pending",input.transport_status==="SEPARATE_ORIGINAL_OWNED_BY_RUNTIME_NOT_REPLAYED");
 ck("new-uninvoked",input.new_subject_status==="NOT_INVOKED");
 return {schema:"P196_FIFTH_THREE_DIRECT_STATIC_COMPARISON_V1",checks,pass:checks.filter(c=>c.pass).length,fail:checks.filter(c=>!c.pass).length,no_native_or_predicate_invocation:true};
}

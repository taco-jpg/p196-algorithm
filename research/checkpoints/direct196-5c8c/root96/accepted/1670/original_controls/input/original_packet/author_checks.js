function check167(input,pin) {
 const c=[],ok=(name,v,detail={})=>c.push({name,pass:!!v,detail}),nrm=s=>s.replace(/\s+/g,"");
 const {source:s,audit:a,names,types,parts,helpers,profiles,plan,base,refs}=input;
 const ns="Direct196Overflow.BSixteenSevenZero";
 const ph=(text,name)=>{const m=new RegExp("^(?:private )?theorem "+name+"\\b([\\s\\S]*?) := by","m").exec(text);return m?m[1].trim():null;};
 const extract=(text,name)=>{const at=text.indexOf("private theorem "+name);if(at<0)return null;const end=text.indexOf("\n\n",text.indexOf(":= by",at));return text.slice(at,end<0?text.length:end);};
 ok("whole source inverse to complete construction parts",s===parts.header+parts.actual+"\n\n"+parts.below+"\n\n"+parts.modes+parts.profiles.join("")+parts.publics+parts.footer);
 ok("five public declarations only",JSON.stringify([...s.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]))===JSON.stringify(names));
 ok("no public predicate or definition",!/^def /m.test(s));
 ok("one exact import",JSON.stringify([...s.matchAll(/^import (\S+)$/gm)].map(x=>x[1]))===JSON.stringify(plan.imports));
 ok("audit imports target only",a.startsWith("import P196."+ns+"\n"));
 for(const [label,text] of [["source",s],["audit",a]]) {
  ok(label+" no admission or unsafe computation",!/\b(?:sorry|admit|unsafe|native_decide)\b|^axiom /m.test(text));
  ok(label+" exact five print endpoints",JSON.stringify([...text.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]))===JSON.stringify(names.map(x=>ns+"."+x)));
 }
 ok("bounded source options",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 20000","set_option maxHeartbeats 1000000"].every(x=>s.includes(x)));
 ok("audit opens wordPrefix namespace",a.includes("open CarryHistory SevenColumnProjection OverflowCarryNormalization"));
 const heads=[[2,0,17],[4,1,15],[8,3,10],[16,7,0]];
 for(let i=0;i<names.length;i++){
  const expected=i<4?"(t n : Nat) (d : Nat → Nat) (room : 5≤n) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 3=["+heads[i]+"]) : False":"(t n u v : Nat) (d : Nat → Nat) (room : 5≤n) (ubit : u<2) (order : v≤u) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 3=[16,7+9*u,9*v]) : u=1";
  ok("complete public header "+names[i],nrm(ph(s,names[i])||"")===nrm(expected));
  ok("complete typed audit "+names[i],nrm(a).includes(nrm("#check (_root_."+ns+"."+names[i]+" : "+types[i].type+")")));
 }
 ok("five audit assertions",(a.match(/^#check /gm)||[]).length===5);

 for(const h of helpers){
  const donor=h.name==="actual_nongrowing_relation"?refs.pair:refs.fixed;
  ok("whole literal accepted donor "+h.name,extract(s,h.name)===h.body&&extract(donor,h.name)===h.body);
 }
 ok("two literal copied helpers",helpers.length===2);
 ok("same relation preserves canonical own width and whole map",parts.actual.includes("∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧")&&parts.actual.includes("(∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i)"));
 ok("same relation derives its positive clock",parts.actual.includes("actual_width_four_positive t L d hL hd")&&parts.actual.includes("ZeroGapASecondActual.previous_columns t L d ht hd"));
 ok("growing mode uses old bound",parts.below.includes("have hb := growing_output_bounds v 1 w a z (by decide) hz hy hv"));
 for(let i=0;i<profiles.length;i++){
  const q=profiles[i],block=parts.profiles[i];
  ok("complete raw source type "+q.name,nrm(ph(s,q.name)||"")===nrm("(s : List Nat) (h : NoOverflow ["+q.out+"] s 0 0) : s=["+q.src+"]"));
  ok("first inverse old API "+q.name,block.includes("nongrowing_inverse_unique "+q.out[0]+" A 0 0 x"));
  ok("raw source uses entire empty tail "+q.name,block.includes("  cases tail2\n")&&block.includes("rw [hs0,hs1,hs2,A"+q.src[0]+",B"+q.src[1]+",C"+q.src[2]+"]"));
  if(q.secondZero)ok("old public zero-zero ports",block.includes("Actual196TwoFourteenOuterOneZero.zero_zero_ports B y hB hy hy1 hv1"));
  else ok("second inverse and far1 "+q.name,block.includes("nongrowing_inverse_unique "+q.out[1]+" B 0 0 y")&&block.includes("rw [lowB,y1] at tail1"));
  if(q.out[2]===0)ok("zero-high-one with original bounds",block.includes("zero_high_one_source C z hC hz hy2 hv2"));
  else ok("last inverse and retained high bit "+q.name,block.includes("nongrowing_inverse_unique "+q.out[2]+" C 0 "+q.thirdHigh+" z"));
 }
 ok("old nonnine inverse not used at0 or9",![...s.matchAll(/:= nongrowing_inverse_unique (\d+) /g)].some(x=>x[1]==="0"||x[1]==="9"));
 ok("zero high-one complete type",nrm(ph(s,"zero_high_one_source")||"")===nrm("(C z : Nat) (hC : C<19) (hz : z<2) (reverse : SevenColumn.carry C z=1) (emission : 0=lowDigit C 0+lowDigit C z) : C=10"));
 ok("zero cell explicit divmod and complete quotient split",parts.modes.includes("Nat.mod_add_div C 10")&&parts.modes.includes("C/10=0 ∨ C/10=1")&&parts.modes.includes("simp only [Nat.zero_add] at reverse"));
 ok("2017 invokes old108 on same e",s.includes("Actual196TwoFourteenOuterOneZero.actual_one_zero_small_impossible\n    (t-1) K 8 e clock (by omega) (by decide) canK source"));
 ok("old clock derived at own K",s.includes("have clock := actual_width_four_positive (t-1) K e (by omega) canK"));
 for(const row of [[2,0,17],[4,1,15],[8,3,10]])ok("old below-second mode "+row.join(","),s.includes("(below_second_mode "+row.join(" ")+" (by decide) (by decide) (by decide))"));
 ok("outer16 uses old nongrowth API",s.includes("exact forward_head_gt_ten_nongrowing q K ad (by omega)"));
 for(const n of ["actual_eight_three_ten_impossible","actual_four_one_fifteen_impossible","actual_two_zero_seventeen_impossible"])ok("same e/K chain application "+n,s.includes("exact "+n+" (t-1) K e (by omega) canK source"));
 ok("family consumer retains original order",s.includes("have u0 : u=0 := by omega\n  have v0 : v=0 := by omega"));
 ok("family consumer uses supplied row",s.includes("actual_sixteen_seven_zero_impossible t n d room can bad"));
 ok("family consumer no row reselection",!s.slice(s.indexOf("theorem actual_sixteen_seven_family_first_bit_one")).includes("previous_columns"));

 ok("old108 complete public type",nrm(ph(refs.fixed,"actual_one_zero_small_impossible")||"")===nrm("(t L u : Nat) (d : Nat → Nat) (ht : 0 < t) (hL : 4 ≤ L) (hu : u ≤ 8) (hd : Canonical (orbit 196 t) d L) (hp : wordPrefix (columnSum d L) 3 = [1,0,u]) : False"));
 ok("old00 cell complete public type",nrm(ph(refs.fixed,"zero_zero_ports")||"")===nrm("(a z : Nat) (_ha : a < 19) (hz : z < 2) (hy : SevenColumn.carry a z = 0) (hv : 0 = lowDigit a 0 + lowDigit a z) : a = 0 ∧ z = 0 ∧ SevenColumn.carry a 0 = 0"));
 const needed=new Set(),terminal=new Set();function visit(m){if(needed.has(m))return;const r=plan.providers[m];if(!r){terminal.add(m);return;}needed.add(m);for(const d of r.imports||[])visit(d);}for(const m of plan.imports)visit(m);
 ok("minimal125-provider graph",needed.size===125&&Object.keys(plan.providers).length===125&&Object.keys(plan.providers).every(m=>needed.has(m)));
 ok("sole standard root Std",JSON.stringify([...terminal])===JSON.stringify(["Std"]));
 ok("125 whole provider tuples remain literal",Object.entries(plan.providers).every(([m,r])=>JSON.stringify(r)===JSON.stringify(base.providers[m])));
 const ix=new Map(plan.topological_order.map((m,i)=>[m,i]));
 ok("complete topological provider order",ix.size===125&&plan.topological_order.length===125&&plan.topological_order.every(m=>(plan.providers[m].imports||[]).every(d=>!plan.providers[d]||ix.get(d)<ix.get(m))));
 const authority=plan.providers["P196.Actual196TwoFourteenOuterOneZeroFixedSourceNext"].evidence;
 ok("old endpoint original three-gate authority retained",authority.original_gate_count===3&&authority.historical_wall_seconds===1210&&authority.fourth_gate_imputed===false&&authority.actions.every(x=>x.original_action.exit_code===0));
 ok("pending158 source not imported",!s.includes("import P196.Direct196Overflow.BFifteenEightFamilyReturn"));
 for(const [key,expected] of Object.entries(input.reference_pins)){const got=pin(refs[key]);ok("complete retained donor identity "+key,got.bytes===expected.bytes&&got.sha256===expected.sha256,{expected:{bytes:expected.bytes,sha256:expected.sha256},actual:got});}
 return {schema:"p196.1670.author-checks.v1",status:c.every(x=>x.pass)?"PASS_AUTHOR_STATIC_CHECKS_SOURCE_ONLY":"AUTHOR_FINDING",checks:c,counts:{pass:c.filter(x=>x.pass).length,fail:c.filter(x=>!x.pass).length},activities:{native:0,checker:0,accepted_proof_replay:0,transition_queries:0,scalar_enumeration:0,object_restoration:0}};
}

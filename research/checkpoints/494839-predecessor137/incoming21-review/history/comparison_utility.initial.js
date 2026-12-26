function checkIncomingActual(R,D,P,H){
 const C=[];function ok(id,pass,evidence){C.push({id,pass:!!pass,evidence});if(!pass)throw Error(id);}
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 for(const [k,r]of Object.entries(R))ok("source_pin:"+k,eq(H.pin(r.text),r.pin),r.pin);
 for(const k of ["source","arithmetic","generic"])for(const d of D[k].declarations){
  ok("full:"+k+":"+d.name,eq(H.pin(d.full),d.full_pin),d.full_pin);
  ok("type:"+k+":"+d.name,eq(H.pin(d.type),d.type_pin),d.type_pin);
  ok("body:"+k+":"+d.name,eq(H.pin(d.body),d.body_pin),d.body_pin);
 }
 const s=R.source.text,a=R.arithmetic.text;
 const imports=t=>Array.from(t.matchAll(/^import (.+)$/gm),m=>m[1]);
 ok("two_actual_imports",eq(imports(s),["P196.W20ScalarT240.Terminal21IncomingTwelfth","P196.W20ScalarT240.Terminal21IncomingTwoColumnArithmetic"]),imports(s));
 ok("arithmetic_Std",eq(imports(a),["Std"]),imports(a));
 ok("explicit_carry_namespace",s.includes("open ExceptionalPrefix PrefixWindow45 JointChargeSupport"),"JointChargeSupport");
 ok("three_actual_one_arithmetic",D.source.declarations.length===3&&D.arithmetic.declarations.length===1,[3,1]);
 ok("generic_pin",eq(R.generic.pin,P.json.source),P.pin);
 ok("whole_generic_body",D.generic.declarations[0].full===P.json.declarations[0].full,P.pin);
 for(const n of ["partialRaw","norm","clock","advance"]){
  const d=(n==="partialRaw"?D.partial_raw_source:D.spec).declarations.find(x=>x.name===n);
  ok("definition:"+n,d.full===P.json.called_repository_apis.find(x=>x.name===n).full,d.full_pin);
 }
 const [formula,relation,endpoint]=D.source.declarations;
 ok("raw_x",formula.type.includes(").getD 10 0 =\n      (a+(V+1)/10)%10+(a+(d+c)/10)%10"),formula.type_pin);
 ok("raw_y",formula.type.includes(").getD 11 0 =\n      (d+(a+(V+1)/10)/10)%10+(d+c)%10"),formula.type_pin);
 ok("rfl_only",formula.body==="by\n  constructor <;> rfl",formula.body_pin);
 const inputs=d=>d.type.slice(d.type.indexOf("(width : Nat)"),d.type.indexOf(" :\n    let Q")).replace(/\s+/g," ");
 ok("actual_generic_inputs",inputs(relation)===inputs(D.generic.declarations[0]),inputs(relation));
 ok("endpoint_inputs",inputs(relation)===inputs(endpoint),inputs(endpoint));
 const bindings=["let Q := rows.getD (b+21) []","let R := rows.getD (b+22) []","let a := Q.getD 10 0","let d := Q.getD 11 0","let c := highCarry (b+21) Q 12","let K := highCarry (b+21) Q 10","let x := R.getD 10 0","let y := R.getD 11 0"];
 for(const t of bindings)ok("same_binding:"+t,relation.body.includes(t)&&D.generic.declarations[0].body.includes(t),t);
 for(const t of ["width rows hc b hb hw12 V h21","V a d c hV ha hd hc1","formula.1.symm.trans outx","formula.2.symm.trans outy","highCarry (b+21) Q 11 = (d+c)/10 := carry11","⟨_,_,_,_,xbound,ybound,parity,_,_,_,_,_,zeroGuard,eighteenGuard⟩","zeroGuard (carry10.symm.trans hk) (hy.trans hz)","eighteenGuard (carry10.symm.trans hk) (hy.trans hz)"])ok("proof_transport:"+t,relation.body.includes(t),t);
 ok("endpoint_statements",endpoint.type.includes("(K=1 → (x+ell)%2=0 → y≠0)")&&endpoint.type.includes("(K=0 → (x+ell)%2=1 → y≤17)"),endpoint.type_pin);
 ok("endpoint_actual_bound",endpoint.body.includes("⟨_,hy,_,zeroGuard,eighteenGuard⟩")&&endpoint.body.includes("by_cases he : (rows.getD (b+22) []).getD 11 0=18"),endpoint.body_pin);
 ok("bounded_arithmetic",a.includes("(hV : V≤18) (ha : a≤18) (hd : d≤18) (hc : c≤1)"),"V,a,d<=18; c<=1");
 ok("arithmetic_proof",D.arithmetic.declarations[0].body==="by\n  dsimp\n  omega",D.arithmetic.declarations[0].body_pin);
 ok("no_later_guard",!/\(h(?:27|36|45|53)\b/.test(relation.type+endpoint.type),relation.type_pin);
 ok("actual_prints",eq(Array.from(s.matchAll(/^#print axioms (.+)$/gm),m=>m[1]),D.source.declarations.map(d=>d.name)),3);
 for(const [k,r]of Object.entries(R))ok("no_placeholder:"+k,!/\b(sorry|admit|native_decide)\b/.test(r.text)&&!/^axiom\s/m.test(r.text),k);
 return {schema:"p196-incoming-two-column-actual-static-comparison-v1",status:"PASS_STATIC_SOURCE_API",checks:C,check_count:C.length,complete_new_actual_declarations:D.source.declarations,complete_arithmetic_declaration:D.arithmetic.declarations[0],complete_generic_bridge:D.generic.declarations[0],execution:{Lean:0,model:0,fixture:0,original_payload:0,controller:0,refs:0}};
}

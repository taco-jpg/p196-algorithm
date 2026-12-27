"use strict";
function build(input){
 const H=new Function(input.hash_helper+";return {utf8,sha256,gitBlob};")();
 const P=new Function(input.parser+";return {decl};")();
 const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
 const ok=(x,m)=>{if(!x)throw Error(m);};
 for(const[k,x]of Object.entries(input.dependencies)){
  const p=pin(x.raw);
  ok(p.bytes===x.pin.bytes&&p.sha256===x.pin.sha256&&p.git_blob===x.pin.git_blob,"pin "+k);
 }
 const qlist=n=>"["+Array.from({length:n},(_,i)=>"q "+i).join(", ")+"]";
 const ylist=n=>"["+Array.from({length:n},(_,i)=>"nextColumns q L "+i).join(", ")+"]";
 const ns=a=>"["+a.join(", ")+"]";
 function frame(row){
  const width=row.grow?"L + 1":"L";
  let s="private theorem "+row.name+"\n"+
   "    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : "+row.hL+" ≤ L)\n"+
   "    (hp : "+qlist(row.prefix.length)+" = "+ns(row.prefix)+")"+
   (row.extraBinder?"\n    "+row.extraBinder:"")+" :\n"+
   "    carry q L = "+row.grow+" ∧ nextWidth q L = "+width+" ∧\n"+
   "    Admissible ("+width+") (nextColumns q L) ∧\n"+
   "    "+ylist(row.out.length)+" = "+ns(row.out)+(row.extraResult||"")+" := by\n";
  for(let i=0;i<row.prefix.length;i++)s+="  have hp"+i+" : q "+i+" = "+row.prefix[i]+" := by\n"+
   "    have he := congrArg (fun xs : List Nat => xs["+i+"]?.getD 0) hp\n    exact he\n";
  const low=[0];s+="  have hl0 : carry q 0 = 0 := rfl\n";
  for(let i=0;i<row.prefix.length;i++){
   low.push(Math.floor((row.prefix[i]+low[i])/10));
   s+="  have hl"+(i+1)+" : carry q "+(i+1)+" = "+low[i+1]+" := by\n"+
    "    change (q "+i+" + carry q "+i+") / 10 = "+low[i+1]+"\n"+
    "    rw [hp"+i+", hl"+i+"]\n";
  }
  s+=row.beforeBack||"";
  const declared=new Set();
  for(const i of row.backOrder){
   if(row.specialBack?.[i])s+=row.specialBack[i];
   else if(row.prefix[i]>=10){
    ok(row.back[i]===1,"high back");s+="  have hb"+i+" : backCarry q L "+i+" = 1 :=\n"+
      "    back_high q L "+i+" hq (by omega) (by omega)\n";
   }else if(row.prefix[i]<=8){
    ok(row.back[i]===0,"small back");s+="  have hb"+i+" : backCarry q L "+i+" = 0 :=\n"+
      "    back_small q L "+i+" hq (by omega) (by omega)\n";
   }else{
    ok(declared.has(i+1)&&row.back[i]===row.back[i+1],"nine prior seed");
    s+="  have hb"+i+" : backCarry q L "+i+" = "+row.back[i]+" :=\n"+
      "    (back_nine_step q L "+i+" hq (by omega) hp"+i+").trans hb"+(i+1)+"\n";
   }declared.add(i);
  }
  s+="  have hClock : carry q L = "+row.grow+" := by\n"+
   "    simpa only [backCarry, Nat.sub_zero] using hb0\n"+
   "  have hWidth : nextWidth q L = "+width+" := by\n    unfold nextWidth\n"+
   (row.grow?"    exact if_neg (by omega)\n":"    exact if_pos hClock\n")+
   "  have hNext : Admissible ("+width+") (nextColumns q L) := by\n"+
   "    have he := NormalizationBridge.admissible_next q L hq\n    rw [hWidth] at he\n    exact he\n";
  for(let i=0;i<row.out.length;i++){
   s+="  have hy"+i+" : nextColumns q L "+i+" = "+row.out[i]+" := by\n";
   if(row.grow&&i===0){
    s+="    have he := next_column_overflow_outer q L hq.1 hClock\n"+
     "    rw [hl1, hp0] at he\n    omega\n";
   }else if(row.grow){
    s+="    have he := growing_balance q L "+i+" hq (by omega) (by omega) hClock\n"+
     "    change nextColumns q L "+i+" + 10 * (carry q "+(i+1)+" + backCarry q L "+(i-1)+") =\n"+
     "      q "+i+" + q "+(i-1)+" + carry q "+i+" + backCarry q L "+i+" at he\n"+
     "    rw [hp"+i+", hp"+(i-1)+", hl"+(i+1)+", hb"+(i-1)+", hl"+i+", hb"+i+"] at he\n    omega\n";
   }else{
    s+="    have he := nongrowing_balance q L "+i+" hq (by omega) hClock\n"+
     "    change nextColumns q L "+i+" + 10 * (carry q "+(i+1)+" + backCarry q L "+i+") =\n"+
     "      2 * q "+i+" + carry q "+i+" + backCarry q L "+(i+1)+" at he\n"+
     "    rw [hp"+i+", hl"+(i+1)+", hb"+i+", hl"+i+", hb"+(i+1)+"] at he\n    omega\n";
   }
  }
  s+=row.afterOutput||"";
  s+="  exact ⟨hClock, hWidth, hNext, by rw ["+row.out.map((_,i)=>"hy"+i).join(", ")+"]"+(row.extraWitness||"")+"⟩\n";
  return {source:s,ledger:{name:row.name,prefix:row.prefix,low,back:row.back,clock:row.grow,out:row.out,minimum_width:row.hL,special_inputs:row.extraBinder||null,extra_result:row.extraResult||null}};
 }


 const frames=input.rows.map(frame),name="seven_twelve_future_guard_obstruction";
 const source=input.imports.map(s=>"import "+s).join("\n")+"\n\n"+
 "/-! SOURCE_ONLY_UNCOMPILED. The fixed seventh coefficient twelve forces an actual forbidden guard at the seventh iterate. -/\n"+
 "open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n"+
 "set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n"+
 "namespace "+input.module+"\n\n"+input.helperNames.map(n=>input.helpers[n]).join("\n\n")+"\n\n"+
 frames.map(x=>x.source).join("\n")+"\n"+input.header+" := "+input.proof+
 "\n#print axioms "+name+"\nend "+input.module+"\n";
 const d=P.decl(source,"theorem "+name),full=input.module+"."+name,type="∀ "+d.domain+", "+d.result;
 const audit="import "+input.module+"\nopen DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n"+
 "set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n"+
 "example : "+type+" := @"+full+"\n\n#print axioms "+full+"\n";
 const meta={schema:"p196-seven-twelve-full5-endpoints-v1",status:input.status,module:input.module,imports:input.imports,
 full_endpoints:1,arguments:[d.names.length],
 endpoints:[{name:full,arguments:d.names.length,argument_names:d.names,header:d.header,complete_type:type}],
 source:pin(source),audit:pin(audit),scope:input.scope,provenance:input.provenance,native_stages:0};
 const ledger={schema:"p196-seven-twelve-actual-frame-ledger-v1",frames:frames.map(x=>x.ledger),
 variable_boundaries:["D7=2+backE7 in {2,3}","U7<=7","Q6=1+backR7 in {1,2}","S6 in {7,8}, actual carryS6=1"],
 clock:[1,1,1,0,0,0,1,0,0,0],
 widths:["L","L+1","L+2","L+3","L+3","L+3","L+3","L+4","L+4","L+4"],
 complete_actual_rows:true,no_tail_premise:true,no_ray_supplier:true,no_realization_claim:true};
 const note=["# Seventh coefficient twelve: guard obstruction","",
 "The only domain is an admissible F row of width at least8 with first8 coefficients [18,16,13,5,17,6,9,12].",
 "Seven actual transition frames use the column equations and real low/reflected carries. A7=2 fixes its reflected carry directly, so no ray or future coefficient premise is used.",
 "The two free reflected bits remain explicit: D7=2+backE7 and Q6=1+backR7. They give U7<=7 and S6=7 or8.",
 "The actual sixth low carry of S equals1. The existing Q-prefix5 supplier provides all three subsequent nongrowth clocks.",
 "The public full5 endpoint returns the SAME iterPairs7 width L+4, admissibility, three clocks, S6 alternatives and carryS6=1.",
 "This is a physical row obstruction. Its actual196/palindrome adapter is a separate composition; no occurrence or arbitrary-tail realization is claimed.",
 "The earlier F7=1 positive necessary states remain untouched. No old census, graph, source proof, or native stage was replayed.",
 "Status: SOURCE_ONLY_UNCOMPILED.",""].join("\n");
 const O={source:{raw:source,pin:pin(source)},audit:{raw:audit,pin:pin(audit)},endpoints:{raw:JSON.stringify(meta,null,2)+"\n"},
 ledger:{raw:JSON.stringify(ledger,null,2)+"\n"},note:{raw:note}};
 for(const x of Object.values(O))if(!x.pin)x.pin=pin(x.raw);
 return O;
}

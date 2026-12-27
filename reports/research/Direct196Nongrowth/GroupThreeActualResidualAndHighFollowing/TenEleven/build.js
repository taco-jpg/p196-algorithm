"use strict";
function build(input){
 const H=new Function(input.hash_helper+";return {utf8,sha256,gitBlob};")();
 const P=new Function(input.parser+";return {decl};")();
 const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
 const ok=(x,m)=>{if(!x)throw Error(m);};
 for(const[k,x]of Object.entries(input.dependencies)){const p=pin(x.raw);ok(JSON.stringify(p)===JSON.stringify(x.pin),"pin "+k);}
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


 const frames=input.rows.map(frame);
 const intro=input.imports.map(x=>"import "+x).join("\n")+"\n\n"+
  "/-! SOURCE_ONLY_UNCOMPILED. Exact same-row two-guard correlations for coefficient-ten and coefficient-eleven seventh exits. -/\n"+
  "open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization Direct196Nongrowth\n"+
  "set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\nnamespace "+input.module+"\n\n";
 const source=intro+input.helper_names.map(n=>input.helpers[n]).join("\n\n")+"\n\n"+
  frames.map(x=>x.source).join("\n")+"\n"+
  input.guard_header+" := "+input.guard_proof+"\n\n#print axioms eleven_following_guard_restriction\n\n"+
  input.corner_header+" := "+input.corner_proof+"\n\n"+
  input.header+" := "+input.proof+"\n\n#print axioms seven_ten_eleven_future_guard_restriction\n\nend "+input.module+"\n";
 const names=["eleven_following_guard_restriction","seven_ten_eleven_future_guard_restriction"];
 const endpoints=names.map(n=>{const d=P.decl(source,"theorem "+n);return{name:input.module+"."+n,arguments:d.names.length,argument_names:d.names,header:d.header,complete_type:"∀ "+d.domain+", "+d.result};});
 const audit="import "+input.module+"\nopen DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization Direct196Nongrowth\n"+
  "set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n"+
  endpoints.map(e=>"example : "+e.complete_type+" := @"+e.name+"\n\n#print axioms "+e.name).join("\n\n")+"\n";
 const meta={schema:"p196-seven-ten-eleven-future-endpoints-v1",status:input.status,module:input.module,imports:input.imports,
  full_endpoints:2,arguments:endpoints.map(x=>x.arguments),endpoints,source:pin(source),audit:pin(audit),scope:input.scope,provenance:input.provenance,native_stages:0};
 const ledger={schema:"p196-seven-ten-eleven-future-ledger-v1",frames:frames.map(x=>x.ledger),
  guarded_S7:[6,9,10,11],F10_Q7_S7:[[4,9],[5,10],[6,11]],F11_Q7_S7:[[10,6],[13,9],[14,10],[15,11]],
  F11_Q7_ten_corner:{A8:9,E8:10,D8:9,U8:9,R8:18,D_back9:0,U_back9:0,F8:[7,16]},
  no_false_claim:true,no_actual196_realization_claim:true};
 const note=["# Remaining coefficient-ten and coefficient-eleven exits","",
  "This source preserves both actual-compatible first8 cases and derives ordinary Lean guard correlations without a tail premise.",
  "The shared actual frame has U6=6,R6=12,Q6=5,S6=11. Q-five supplies the same width/admissibility and all three later nongrowth clocks.",
  "The generic S-point retains both exact guards at6 and7. Together they force S7 to6,9,10 or11; the14 and15 arms contradict the actual T reflected inlet.",
  "For F7=10 the same actual next-column equations additionally exclude Q7=1, leaving Q7/S7=(4,9),(5,10),(6,11).",
  "For F7=11 the four Q7/S7 pairs are(10,6),(13,9),(14,10),(15,11). The first pair forces A8/E8/D8/U8/R8=9/10/9/9/18, both D/U reflected9 bits0, and F8=7 or16.",
  "Both exit cases still have necessary local positive states. No complete impossibility, symmetric finite realization or actual196 occurrence is claimed.",
  "The old census was read, not executed. The separate new column8 DATA keeps all exposed reflected9 bits free; its finite windows are not proof premises.",
  "Status: SOURCE_ONLY_UNCOMPILED.",""].join("\n");
 const O={source:{raw:source,pin:pin(source)},audit:{raw:audit,pin:pin(audit)},endpoints:{raw:JSON.stringify(meta,null,2)+"\n"},ledger:{raw:JSON.stringify(ledger,null,2)+"\n"},note:{raw:note}};
 for(const x of Object.values(O))if(!x.pin)x.pin=pin(x.raw);
 return O;
}

"use strict";
function build(input){
 const H=new Function(input.hash_helper+";return {utf8,sha256,gitBlob};")(),P=new Function(input.parser+";return {decl};")();
 const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
 const ok=(b,m)=>{if(!b)throw Error(m);};
 for(const[k,x]of Object.entries(input.dependencies))ok(JSON.stringify(pin(x.raw))===JSON.stringify(x.pin),"pin "+k);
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


 const frames=input.rows.map(frame),name="one_zero_prefix_future_split";
 const source=input.imports.map(s=>"import "+s).join("\n")+"\n\n"+
 "/-! SOURCE_ONLY_UNCOMPILED. The one-zero boundary retains both later sixth-coefficient alternatives. -/\n"+
 "open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n"+
 "set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n"+
 "namespace "+input.module+"\n\n"+input.helperNames.map(n=>input.helpers[n]).join("\n\n")+"\n\n"+
 frames.map(x=>x.source).join("\n")+"\n"+input.tailLemma+"\n"+
 input.header+" := "+input.proof+"\n#print axioms "+name+"\nend "+input.module+"\n";
 const d=P.decl(source,"theorem "+name),full=input.module+"."+name,type="∀ "+d.domain+", "+d.result;
 const audit="import "+input.module+"\nopen DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n"+
 "set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n"+
 "example : "+type+" := @"+full+"\n\n#print axioms "+full+"\n";
 const meta={schema:"p196-one-zero-exit-endpoints-v1",status:input.status,module:input.module,imports:input.imports,full_endpoints:1,arguments:[d.names.length],
 endpoints:[{name:full,arguments:d.names.length,argument_names:d.names,header:d.header,complete_type:type}],source:pin(source),audit:pin(audit),scope:input.scope,
 provenance:input.provenance,native_stages:0};
 const ledger={schema:"p196-one-zero-exit-ledger-v1",frames:frames.map(x=>x.ledger),
 variable_tail:"F9 is not supplied; actual three growing equations at9 give D9<=12 and D9=9 implies F9=6 or15.",
 conditional:"If R-back6=0, Q5=14 and S5=13. Otherwise the actual D/U nine pairs force U-back9=1 and D9=9.",
 clock:[1,1,1,0,0,0,1,0,0,0],widths:["L","L+1","L+2","L+3","L+3","L+3","L+3","L+4","L+4","L+4"],no_realization_claim:true};
 const note=["# One-zero exit future","",input.note,
 "All three later nongrowth clocks and the same iterPairs6/7 widths are retained.",
 "The proof never supplies F9 or a later coefficient. Actual reflected carries remain free until the recurrences constrain them.",
 "The R-back6=0 branch gives S5=13 through the existing Q14 supplier. The other branch forces D9=9, then F9=6 or15 through three actual growing balances.",
 "The complete first9 F prefix is compatible with the separately retained cut7 family3/next-zero interface, but that actual24 composition is not claimed here.",
 "Status: SOURCE_ONLY_UNCOMPILED; independent and native review pending.",""].join("\n");
 const O={source:{raw:source,pin:pin(source)},audit:{raw:audit,pin:pin(audit)},endpoints:{raw:JSON.stringify(meta,null,2)+"\n"},
 ledger:{raw:JSON.stringify(ledger,null,2)+"\n"},note:{raw:note}};
 for(const x of Object.values(O))if(!x.pin)x.pin=pin(x.raw);return O;
}

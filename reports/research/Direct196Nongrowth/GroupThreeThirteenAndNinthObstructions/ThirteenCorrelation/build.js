"use strict";
function build(input){
 const H=new Function(input.hash_helper+";return {utf8,sha256,gitBlob};")();
 const P=new Function(input.parser+";return {decl};")();
 const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
 const ok=(x,m)=>{if(!x)throw Error(m);};
 for(const[k,x]of Object.entries(input.dependencies)){
  const p=pin(x.raw);ok(p.bytes===x.pin.bytes&&p.sha256===x.pin.sha256&&p.git_blob===x.pin.git_blob,"pin "+k);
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


 const frames=input.rows.map(frame),name="seven_thirteen_future_guard_restriction";
 const opens="open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization Direct196Nongrowth\n";
 const options="set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n";
 const source=input.imports.map(s=>"import "+s).join("\n")+"\n\n"+
 "/-! SOURCE_ONLY_UNCOMPILED. An exact seventh-iterate guard retains both wraps after the coefficient-thirteen exit. -/\n"+
 opens+options+"\nnamespace "+input.module+"\n\n"+
 input.helperNames.map(n=>input.helpers[n]).join("\n\n")+"\n\n"+
 frames.map(x=>x.source).join("\n")+"\n"+input.header+" := "+input.proof+
 "\n#print axioms "+name+"\nend "+input.module+"\n";
 const d=P.decl(source,"theorem "+name),full=input.module+"."+name,type="∀ "+d.domain+", "+d.result;
 const audit="import "+input.module+"\n"+opens+options+"\nexample : "+type+" := @"+full+"\n\n#print axioms "+full+"\n";
 const meta={schema:"p196-seven-thirteen-full5-endpoints-v1",status:input.status,module:input.module,imports:input.imports,
 full_endpoints:1,arguments:[d.names.length],endpoints:[{name:full,arguments:d.names.length,argument_names:d.names,header:d.header,complete_type:type}],
 source:pin(source),audit:pin(audit),scope:input.scope,provenance:input.provenance,native_stages:0};
 const ledger={schema:"p196-seven-thirteen-actual-frame-ledger-v1",frames:frames.map(x=>x.ledger),
 tail_identities:["A8=outputF8+3+backF8<=13","E8=outputA8+3+backA8<=13","D8=outputE8+backE8<=10"],
 unconditional:["U7=8+backD8","R6=10+backU7","Q6+19=2R6+backR7","S6=Q6+6","carryS6=1"],
 guarded:["backU7=1","U7=9","backU8=1","backD8=1","D8=9","U8=9","backD9=1","backU9=1","E8=8","A8=5","F8=1 or10"],
 clock:[1,1,1,0,0,0,1,0,0,0],
 widths:["L","L+1","L+2","L+3","L+3","L+3","L+3","L+4","L+4","L+4"],
 actual_guard:"DoubleLowGuard on S6 with both actual reflected inlet sums",
 no_tail_premise:true,no_ray_supplier:true,no_realization_claim:true};
 const note=["# Seventh coefficient thirteen: guarded next-coefficient restriction","",
 "The five original arguments give only an admissible F row, width at least9, and first8 [18,16,13,5,17,6,9,13].",
 "The source returns the SAME seventh iterate, width L+4, admissibility, and all three later nongrowth clocks without any guard.",
 "The literal DoubleLowGuard at its actual column6 appears only in the conclusion. Both actual mirrored carry sums are retained.",
 "If U-back7 were0, actual Q6 would be1 or2 and S6 would be7 or8 with low carry1, contradicting that guard.",
 "The surviving arm forces U7=9 and D/U8=9, with the four specified reflected bits. Actual growing output identities bound A8/E8 by13 and D8 by10.",
 "They then force E8=8, A8=5, and the two real F8 wraps1 or10. Neither wrap is discarded.",
 "No coefficient8 or later carry is supplied. No finite ray, census, old graph, actual196 occurrence or finite symmetric realization is asserted.",
 "The actual canonical palindrome adapter is a separate Root-owned composition.",
 "Status: SOURCE_ONLY_UNCOMPILED.",""].join("\n");
 const O={source:{raw:source,pin:pin(source)},audit:{raw:audit,pin:pin(audit)},endpoints:{raw:JSON.stringify(meta,null,2)+"\n"},
 ledger:{raw:JSON.stringify(ledger,null,2)+"\n"},note:{raw:note}};
 for(const x of Object.values(O))if(!x.pin)x.pin=pin(x.raw);return O;
}

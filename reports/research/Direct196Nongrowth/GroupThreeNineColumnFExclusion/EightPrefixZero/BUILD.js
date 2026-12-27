"use strict";
function build(input){
 const H=new Function(input.hash_helper+";return {utf8,sha256,gitBlob};")();
 const P=new Function(input.parser+";return {decl};")();
 const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
 const ok=(x,m)=>{if(!x)throw Error(m);};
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
 const prelude=input.imports.map(s=>"import "+s).join("\n")+"\n\n"+
  "/-! SOURCE_ONLY_UNCOMPILED. Actual finite carry identities; no chosen tail or numeric orbit. -/\n"+
  "open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n"+
  "set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n"+
  "namespace "+input.module+"\n\n";
 const names=["q_five_prefix_three_nongrowth","q_fourteen_prefix_three_nongrowth","eight_prefix_back_zero_future"];
 const blocks=[input.fragments.q5Header+" := "+input.fragments.q5Proof,
  input.fragments.q14Header+" := "+input.fragments.q14Proof,
  input.fragments.mainHeader+" := "+input.fragments.mainProof];
 const source=prelude+
  input.helperNames.map(n=>input.helpers[n]).join("\n\n")+"\n\n"+
  frames.map(x=>x.source).join("\n")+"\n"+input.fragments.frameT+"\n"+input.fragments.frameW+"\n"+
  blocks.join("\n")+"\n"+names.map(n=>"#print axioms "+n).join("\n")+"\nend "+input.module+"\n";
 const endpoints=names.map(n=>{
  const d=P.decl(source,"theorem "+n);
  return{name:n,fully_qualified_name:input.module+"."+n,arguments:d.names.length,argument_names:d.names,complete_type:"∀ "+d.domain+", "+d.result,header:d.header};
 });
 const audit="import "+input.module+"\n"+
  "open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n"+
  "set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n"+
  endpoints.map(e=>"example : "+e.complete_type+" := @"+e.fully_qualified_name+"\n\n#print axioms "+e.fully_qualified_name+"\n").join("\n");
 const metadata={schema:"p196-eight-prefix-zero-full-types-v1",status:"SOURCE_ONLY_UNCOMPILED",module:input.module,imports:input.imports,full_endpoints:3,arguments:endpoints.map(e=>e.arguments),endpoints,source:pin(source),audit:pin(audit),helper_provenance:{source:input.dependencies.prior_zero.pin,literal_helpers:input.helperNames},scope:input.scope,native_stages:0};
 const ledger={schema:"p196-eight-prefix-zero-actual-frame-ledger-v1",frames:frames.map(x=>x.ledger),terminal_bounds:{T4:[11,12],W4:[0,5]},clock:[1,1,1,0,0,0,1,0,0,0],stage_widths:["L","L+1","L+2","L+3","L+3","L+3","L+3","L+4","L+4","L+4"],new_tail_values:[],diagnostic_only:input.diagnostic_only};
 const note=[
  "# Eight-column zero-back future","",
  "The first eight F coefficients and actual backF6=0 suffice. No coefficient at index8 or later is supplied.",
  "The actual chain gives A6=15,A7=18; E6=11,E7=15; D6=1,D7=8; U6=3,U7>=16; R6=7; Q5=14; S5=13.",
  "The generic Q-prefix5 lemma keeps T4 only in[11,12] and W4<=5; these bounds suffice for the three later nongrowth clocks.",
  "The full6 result identifies the literal iterPairs6 and iterPairs7 words and their widths. It does not assume or name independent future rows.",
  "The older stronger zero-prefix13 packet is immutable. This is a separate weaker-premise supplier, not a source repair.",
  "The seven private primitive helper bodies are literal prior-zero copies. New prefix arithmetic uses the same public Foundation recurrences.",
  "The saved small-stop prefix analysis is diagnostic necessary overapproximation only, is not imported by Lean, and does not assert symmetric realization or actual196 occurrence.",
  "Status: source-only, independent review and native compile/replay/audit pending.",""
 ].join("\n");
 const files={source:{raw:source,pin:pin(source)},audit:{raw:audit,pin:pin(audit)},endpoints:{raw:JSON.stringify(metadata,null,2)+"\n"},ledger:{raw:JSON.stringify(ledger,null,2)+"\n"},note:{raw:note}};
 for(const x of Object.values(files))if(!x.pin)x.pin=pin(x.raw);
 return files;
}

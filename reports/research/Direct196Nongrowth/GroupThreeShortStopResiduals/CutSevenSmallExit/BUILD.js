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

 const frames=input.rows.map(frame);
 const prelude=input.imports.map(s=>"import "+s).join("\n")+"\n\n"+
  "/-! SOURCE_ONLY_UNCOMPILED. Small seventh exit; the coefficient-one boundary remains explicit. -/\n"+
  "open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n"+
  "set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n"+
  "namespace "+input.module+"\n\n";
 const names=["seven_prefix_small_exit_future","seven_prefix_back_zero_future_split"];
 const blocks=[input.fragments.mainHeader+" := "+input.fragments.mainProof,
   input.fragments.splitHeader+" := "+input.fragments.splitProof];
 const source=prelude+input.helperNames.map(n=>input.helpers[n]).join("\n\n")+"\n\n"+
  frames.map(x=>x.source).join("\n")+"\n"+blocks.join("\n")+"\n"+
  names.map(n=>"#print axioms "+n).join("\n")+"\nend "+input.module+"\n";
 const endpoints=names.map(n=>{
  const d=P.decl(source,"theorem "+n);
  return{name:n,fully_qualified_name:input.module+"."+n,arguments:d.names.length,
   argument_names:d.names,complete_type:"∀ "+d.domain+", "+d.result,header:d.header};
 });
 const audit="import "+input.module+"\n"+
  "open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n"+
  "set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n"+
  endpoints.map(e=>"example : "+e.complete_type+" := @"+e.fully_qualified_name+
   "\n\n#print axioms "+e.fully_qualified_name+"\n").join("\n");
 const metadata={schema:"p196-seven-small-exit-full-types-v1",status:"SOURCE_ONLY_UNCOMPILED",module:input.module,
  imports:input.imports,full_endpoints:2,arguments:endpoints.map(e=>e.arguments),endpoints,
  source:pin(source),audit:pin(audit),scope:input.scope,
  helper_provenance:{source:input.dependencies.prior_zero.pin,literal_helpers:input.helperNames},
  public_supplier:{source:input.dependencies.zero8.pin,packet:input.provenance.new_zero8,status:input.provenance.new_zero8_status},
  native_stages:0};
 const ledger={schema:"p196-seven-small-exit-frame-ledger-v1",frames:frames.map(x=>x.ledger),
  variable_chain:["F7 in [0,8] except1","A7 in [9,17] except10","E7 in [5,14] except7",
  "D7 in [1,10] except9","U6=3 or (U6=4 and U7<=1)","R6<=8","Q5=14","S5=13"],
  clock:[1,1,1,0,0,0,1,0,0,0],widths:["L","L+1","L+2","L+3","L+3","L+3","L+3","L+4","L+4","L+4"],
  split:{backF6:0,derived_F7_upper:9,exception:1,nine_arm_supplier:"eight_prefix_back_zero_future"},
  arbitrary_tail:true,global_realization_claim:false};
 const note=["# Seven-column small-exit future","",
  "The first endpoint keeps the exact seven-column F prefix and allows every coefficient at index7 from0 through8 except1.",
  "Actual recurrences give A7 in[9,17] except10, E7 in[5,14] except7, and D7 in[1,10] except9.",
  "If D7<=8 then U6=3. The real D7=10 boundary gives U6=4 and U7<=1. Both branches imply R6<=8, Q5=14 and S5=13.",
  "The public Q-prefix supplier retains the literal future rows, exact widths and three nongrowth clocks. No later coefficient is supplied.",
  "The second endpoint derives F7<=9 from backF6=0 and F6=9, keeps F7=1, and reuses the earlier zero8 theorem for F7=9.",
  "Seven private Foundation helper bodies are copied literally from the reviewed earlier zero branch. The new proof uses analytic inequalities and actual carry equations.",
  "No actual196 occurrence, complete cut7 exclusion, arbitrary-tail realization, or native verification is claimed.",
  "Status: SOURCE_ONLY_UNCOMPILED. New zero8 dependency is author-checked; independent review and native verification remain separate.",""].join("\n");
 const files={source:{raw:source,pin:pin(source)},audit:{raw:audit,pin:pin(audit)},
  endpoints:{raw:JSON.stringify(metadata,null,2)+"\n"},ledger:{raw:JSON.stringify(ledger,null,2)+"\n"},note:{raw:note}};
 for(const x of Object.values(files))if(!x.pin)x.pin=pin(x.raw);
 return files;
}

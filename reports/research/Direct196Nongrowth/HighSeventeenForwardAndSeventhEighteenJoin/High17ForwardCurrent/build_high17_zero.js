function buildHighSeventeenZeroGuard(input){
 const {H,U}=new Function(input.engine+input.parser+"return {H,U};")();
 for(const d of input.dependencies)U.exactPin(d.raw,d.pin,d.role);
 const ok=(p,s)=>{if(!p)throw Error(s);};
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
 const declarations=input.helpers.join("\n\n")+"\n\n"+frames.map(f=>f.source).join("\n")+"\n"+input.endpoint;
 const out=new Function(input.sharedBuilder+"return buildActualPortModule;")()({...input,endpoints:[{name:input.name,arity:7,declaration:declarations}]});
 return {...out,ledger:JSON.stringify({schema:"p196-high17-zero-forward-guard-ledger-v1",status:"SOURCE_ONLY_UNCOMPILED",frames:frames.map(f=>f.ledger),retained_cases:[[17,0]],consequence:"SAME high17 zero frame has S7=14; guards7/8 leave S8=4/5/6 with correlated D/U/R ninth back bits",native:0},null,2)+"\n"};
}
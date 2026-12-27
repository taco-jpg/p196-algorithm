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


 const fr=frame(input.row),end="\nend "+input.module+"\n",base=input.dependencies.parent_source.raw;
 ok(base.endsWith(end),"literal namespace ending");
 const addition=fr.source+"\n"+input.point_header+" := "+input.point_proof+"\n"+
 input.header+" := "+input.proof+"\n#print axioms seven_thirteen_future_guard_obstruction\n";
 const prefix=base.slice(0,-end.length),source=prefix+"\n"+addition+end;
 ok(source.slice(0,prefix.length)+end===base,"exact whole old-source inverse");
 const names=["seven_thirteen_future_guard_restriction","seven_thirteen_future_guard_obstruction"];
 const endpoints=names.map(n=>{const d=P.decl(source,"theorem "+n);return{
 name:input.module+"."+n,arguments:d.names.length,argument_names:d.names,header:d.header,
 complete_type:"∀ "+d.domain+", "+d.result};});
 const audit=input.dependencies.parent_audit.raw+"\nexample : "+endpoints[1].complete_type+" := @"+endpoints[1].name+
 "\n\n#print axioms "+endpoints[1].name+"\n";
 const meta={schema:"p196-seven-thirteen-two-guards-endpoints-v1",status:input.status,module:input.module,
 imports:input.imports,full_endpoints:2,arguments:endpoints.map(e=>e.arguments),endpoints,source:pin(source),audit:pin(audit),
 exact_old_source_inverse:input.dependencies.parent_source.pin,exact_old_audit_prefix:input.dependencies.parent_audit.pin,
 scope:input.scope,provenance:input.provenance,native_stages:0};
 const delta={schema:"p196-seven-thirteen-two-guards-delta-v1",
 parent_source:input.dependencies.parent_source.pin,current_source:pin(source),
 parent_audit:input.dependencies.parent_audit.pin,current_audit:pin(audit),
 source_prefix_bytes:pin(prefix).bytes,inserted_source:pin("\n"+addition),
 source_inverse:"Remove the single appended block immediately before the final namespace end.",
 audit_inverse:"Remove the one appended second example and axiom print; complete original audit is the literal prefix.",
 unchanged_public_header:pin(endpoints[0].header),unchanged_public_type:pin(endpoints[0].complete_type),
 old_source_status:"SOURCE_ONLY_UNCOMPILED",new_status:"SOURCE_ONLY_UNCOMPILED"};
 const ledger={schema:"p196-seven-thirteen-two-guards-ledger-v1",frame:fr.ledger,
 actual_R_prefix:[5,11,3,8,8,17,11,9,9],
 delta_zero:{Q6_7_8:[3,9,9],S6:9,S7:[12,13],S_low7:1,guard7:false},
 delta_one:{Q6_7_8:[4,0,0],S6_7_8:[10,4,0],S_low7:1,S_back8:0,T6:1,T8_upper:1,T_low7:0,T_back8:0,guard7:false},
 guard6_used_only_for_actual_R_prefix:true,guard7_exact_mirrored_sums:true,
 no_older_join_enumeration:true,no_actual196_realization_claim:true};
 const note=["# Two actual guards exclude the coefficient-thirteen exit","",
 "The complete earlier full5 restriction source and its imported audit are retained literally. A second full5 endpoint adds the SAME S6 guard implies failure of the SAME S7 guard.",
 "The first guard supplies U7=U8=9 and reflected U carries7/8/9 equal1. Actual nongrowing emissions give R6/7/8=11/9/9.",
 "The one actual reflected R bit is preserved through both nines. Its zero arm gives Q6/7/8=3/9/9 and S7=12 or13 with low carry1.",
 "Its one arm gives Q6/7/8=4/0/0 and S6/7/8=10/4/0. The actual T6=1 and T8<=1 imply its relevant low/reflected carries are0.",
 "Hence the one arm has exactly DoubleLowGuard4 1 0, which is false. Both cases are ordinary Lean arithmetic over actual row identities.",
 "All original five caller arguments, width, admissibility, three later nongrowth clocks and the two earlier F8 wraps remain available.",
 "No older-join census, arbitrary tail, finite realization, actual196 occurrence or native execution is claimed.",
 "The preliminary older F13 join is superseded, not asserted as a checked theorem.",
 "Status: SOURCE_ONLY_UNCOMPILED.",""].join("\n");
 const O={source:{raw:source,pin:pin(source)},audit:{raw:audit,pin:pin(audit)},
 endpoints:{raw:JSON.stringify(meta,null,2)+"\n"},delta:{raw:JSON.stringify(delta,null,2)+"\n"},
 ledger:{raw:JSON.stringify(ledger,null,2)+"\n"},note:{raw:note}};
 for(const x of Object.values(O))if(!x.pin)x.pin=pin(x.raw);
 return O;
}

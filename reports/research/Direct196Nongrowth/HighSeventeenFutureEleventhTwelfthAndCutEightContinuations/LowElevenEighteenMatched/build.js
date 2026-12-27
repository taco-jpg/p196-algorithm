function makeSetup(){
const ls=[],add=s=>ls.push("    "+s);
for(const q of ["k","j","c","b"]){
 const ha="h"+q,ng={k:"hKNG",j:"hJNG",c:"hCNG",b:"hBNG"}[q],mp={k:"hKJ",j:"hJC",c:"hCB",b:"hBF"}[q],nxt={k:"j",j:"c",c:"b",b:"f"}[q];
 for(let i=8;i<=12;i++)add("have b_"+q+i+" := back_bit "+q+" (N+1) "+i+" "+ha);
 for(let i=9;i<=11;i++)add("have l_"+q+i+" := carry_bounded "+q+" (N+1) "+ha+".2.2.1 "+i+" (by omega)");
 for(let i=8;i<=10;i++){
  add("have lc_"+q+i+" := column_equation "+q+" "+i);
  add("change output "+q+" "+i+" + 10*carry "+q+" "+(i+1)+" = "+q+" "+i+" + carry "+q+" "+i+" at lc_"+q+i);
  add("have o_"+q+i+" : output "+q+" "+i+" < 10 := Nat.mod_lt _ (by decide)");
  add("have ng_"+q+i+" := nongrowing_balance "+q+" (N+1) "+i+" "+ha+" (by omega) "+ng);
  add("rw ["+mp+" "+i+" (by omega)] at ng_"+q+i);
  add("change "+nxt+" "+i+" + 10*(carry "+q+" "+(i+1)+" + backCarry "+q+" (N+1) "+i+") = 2*"+q+" "+i+" + carry "+q+" "+i+" + backCarry "+q+" (N+1) "+(i+1)+" at ng_"+q+i);
 }
 add("have bs_"+q+"10 := back_step "+q+" (N+1) 10 "+ha+" (by omega)");
 add("change backCarry "+q+" (N+1) 10 = ("+q+" 10 + backCarry "+q+" (N+1) 11)/10 at bs_"+q+"10");
}
add("have bs_k11 := back_step k (N+1) 11 hk (by omega)");
add("change backCarry k (N+1) 11 = (k 11 + backCarry k (N+1) 12)/10 at bs_k11");
for(let i=8;i<=12;i++)add("have b_m"+i+" := back_bit m N "+i+" hm");
for(let i=9;i<=12;i++)add("have l_m"+i+" := carry_bounded m N hm.2.2.1 "+i+" (by omega)");
for(let i=10;i<=11;i++){
 add("have q_m"+i+" := hm.2.2.1 "+i+" (by omega)");
 add("have lc_m"+i+" := column_equation m "+i);
 add("change output m "+i+" + 10*carry m "+(i+1)+" = m "+i+" + carry m "+i+" at lc_m"+i);
 add("have o_m"+i+" : output m "+i+" < 10 := Nat.mod_lt _ (by decide)");
}
for(let i=9;i<=10;i++){add("have bs_m"+i+" := back_step m N "+i+" hm (by omega)");add("change backCarry m N "+i+" = (m "+i+" + backCarry m N "+(i+1)+")/10 at bs_m"+i);}
for(let i=9;i<=11;i++){
 add("have gm"+i+" := growing_balance m N "+i+" hm (by decide) (by omega) hMGrow");
 add("rw [hMK "+i+" (by omega)] at gm"+i);
 add("change k "+i+" + 10*(carry m "+(i+1)+" + backCarry m N "+(i-1)+") = m "+i+" + m "+(i-1)+" + carry m "+i+" + backCarry m N "+i+" at gm"+i);
}
return ls.join("\n")+"\n";
}
function build(I){
 const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl};")(),pin=s=>({git_blob:H.gitBlob(H.utf8(s)),bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s))});
 const old=P.decl(I.parent.source.raw,"theorem "+I.parent.endpoint),domain=old.domain+"\n    (hRoomNext : 11<N)";
 const result="("+old.result+") ∧\n    ("+I.extra+")";
 const proof=I.proof_start+makeSetup()+I.proof_common+I.proof_nine+I.proof_ten_a+I.proof_ten_b;
 const header="theorem "+I.endpoint+"\n    "+domain+" :\n    "+result;
 const source=["import "+I.parent.module,"import "+I.ray.module,"","/-! SOURCE_ONLY_UNCOMPILED. Additive matched corner restriction. All old28 conclusions remain; the existing finite nine ray removes one next reflected-carry subcase. No scalar census is used. -/",I.settings,"namespace "+I.module,"",I.helpers,"",header+" := "+proof,"","#print axioms "+I.endpoint,"end "+I.module,""].join("\n");
 const d=P.decl(source,"theorem "+I.endpoint),fq=I.module+"."+I.endpoint;
 if(d.names.length!==29)throw Error("arity29");
 const audit=["import "+I.module,"",I.settings,"","example\n    "+domain+" :\n    "+result+" := by","  exact "+fq+" "+d.names.join(" "),"","#print axioms "+fq,""].join("\n");
 const metadata=JSON.stringify({schema:"p196-eleven-eighteen-matched-next-endpoints-v1",status:I.status,module:I.module,endpoints:[{name:I.endpoint,arity:d.names.length,arguments:d.names,complete_type:"∀ "+domain+", "+result}],source:pin(source),audit:pin(audit),parent:I.parent.source.pin,ray:I.ray.source.pin,native:0},null,2)+"\n";
 const note=JSON.stringify({schema:"p196-eleven-eighteen-matched-next-note-v1",status:I.status,scope:I.scope,source:pin(source),audit:pin(audit),exact_parent_domain:old.domain,only_added_caller:"hRoomNext : 11<N",old_parent_result:pin(old.result),new_result:pin(result),helper_names:I.helper_names,helper_donor:I.parent.source.pin,retained_ray:I.ray.source.pin,setup:pin(makeSetup()),native:0},null,2)+"\n";
 return Object.fromEntries(Object.entries({source,audit,metadata,note}).map(([k,raw])=>[k,{raw,pin:pin(raw)}]));
}
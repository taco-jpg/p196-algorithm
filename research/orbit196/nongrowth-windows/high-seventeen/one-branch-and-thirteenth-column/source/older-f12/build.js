function makeSetup(){
 const lines=[],add=s=>lines.push("    "+s);
 for(const q of ["m","k","j","c","b"]){
  const width=q==="m"?"N":"(N+1)",ha="h"+q;
  for(const [tag,idx,next]of [["p","(i+2)","(i+3)"],["n","(i+3)","(i+4)"]]){
   const v=tag+"_"+q;
   add("have "+v+" := column_constraints "+q+" "+width+" "+idx+" "+ha+" (by omega)");
   add("change "+q+" "+idx+"≤18 ∧ carry "+q+" "+idx+"≤1 ∧ carry "+q+" "+next+"≤1 ∧");
   add("  backCarry "+q+" "+width+" "+idx+"≤1 ∧ backCarry "+q+" "+width+" "+next+"≤1 ∧");
   add("  10*carry "+q+" "+next+"≤"+q+" "+idx+"+carry "+q+" "+idx+" ∧");
   add("  "+q+" "+idx+"+carry "+q+" "+idx+"≤10*carry "+q+" "+next+"+9 ∧");
   add("  10*backCarry "+q+" "+width+" "+idx+"≤"+q+" "+idx+"+backCarry "+q+" "+width+" "+next+" ∧");
   add("  "+q+" "+idx+"+backCarry "+q+" "+width+" "+next+"≤10*backCarry "+q+" "+width+" "+idx+"+9 at "+v);
   add("obtain ⟨"+["q","l","ln","b","bn","ll","lu","bl","bu"].map(x=>v+"_"+x).join(",")+"⟩ := "+v);
  }
 }
 for(const q of ["k","j","c","b"]){
  const ng={k:"hKNG",j:"hJNG",c:"hCNG",b:"hBNG"}[q],mp={k:"hKJ",j:"hJC",c:"hCB",b:"hBF"}[q],nxt={k:"j",j:"c",c:"b",b:"f"}[q];
  add("have ng_"+q+" := nongrowing_balance "+q+" (N+1) (i+3) h"+q+" (by omega) "+ng);
  add("rw ["+mp+" (i+3) (by omega)] at ng_"+q);
  add("change "+nxt+" (i+3)+10*(carry "+q+" (i+4)+backCarry "+q+" (N+1) (i+3)) =");
  add("  2*"+q+" (i+3)+carry "+q+" (i+3)+backCarry "+q+" (N+1) (i+4) at ng_"+q);
 }
 add("have gm := growing_balance m N (i+3) hm (by omega) hRoomNext hMG");
 add("rw [hMK (i+3) hRoomNext] at gm");
 add("have hPred : i+3-1=i+2 := by omega");
 add("rw [hPred] at gm");
 add("change k (i+3)+10*(carry m (i+4)+backCarry m N (i+2)) =");
 add("  m (i+3)+m (i+2)+carry m (i+3)+backCarry m N (i+3) at gm");
 return lines.join("\n")+"\n";
}
function build(I){
const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl};")(),pin=s=>({git_blob:H.gitBlob(H.utf8(s)),bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s))});
const d=P.decl(I.parent.source.raw,"theorem "+I.parent.endpoint);
const domain=d.domain+"\n    (hRoomNext : i+3<N)",result="("+d.result+") ∧\n    ("+I.extra+")";
const proof=I.proof_start+makeSetup()+I.proof_first+I.proof_second+I.proof_third;
const source=["import "+I.parent.module,"import P196.Direct196Nongrowth.OlderHighAdjacentBounds","",
"/-! SOURCE_ONLY_UNCOMPILED. Whole matched31 retained; conditional next-column13..16 classification. The first of three inherited profiles is excluded using the existing growing-next bound. Both remaining M phases are kept. -/",I.settings,
"namespace "+I.module,"",I.helpers,"","theorem "+I.endpoint+"\n    "+domain+" :\n    "+result+" := "+proof,"","#print axioms "+I.endpoint,"end "+I.module,""].join("\n");
const nd=P.decl(source,"theorem "+I.endpoint),fq=I.module+"."+I.endpoint;
if(nd.names.length!==32)throw Error("arity32");
const audit=["import "+I.module,"",I.settings,"","example\n    "+domain+" :\n    "+result+" := by","  exact "+fq+" "+nd.names.join(" "),"","#print axioms "+fq,""].join("\n");
const metadata=JSON.stringify({schema:"p196-high17-nine-twelfth-matched-endpoints-v1",status:I.status,module:I.module,endpoints:[{name:I.endpoint,arity:32,arguments:nd.names,complete_type:"∀ "+domain+", "+result}],source:pin(source),audit:pin(audit),parent:I.parent.source.pin,bounds:I.bounds.pin,native:0},null,2)+"\n";
const note=JSON.stringify({schema:"p196-high17-nine-twelfth-matched-proof-note-v1",status:I.status,source:pin(source),audit:pin(audit),scope:I.scope,old_domain:d.domain,only_added_input:"hRoomNext : i+3<N",retained_old_result:pin(d.result),new_result:pin(result),literal_private_helper_donor:I.parent.source.pin,helper_names:I.helper_names,existing_bound:I.bounds.pin,actual_obligation:"Derive12<N at i=9 from canonical width>=14. Current canonical width>=13 and F12<=16 exclude W13 by symmetry F12=F0=18.",native:0},null,2)+"\n";
return Object.fromEntries(Object.entries({source,audit,metadata,note}).map(([k,raw])=>[k,{raw,pin:pin(raw)}]));
}
function phaseSource(t,families,indices){
 const nt=t+1, S=families[t], blocks=[];
 let text="import P196.N228RootPrefix173Third.Data\n\nnamespace N228RootPrefix173Third\nopen N152CarrySeparation.TerminalPrefixProduct.LiteralBridge\nopen N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate\nopen N76LiteralBridge\nset_option Elab.async false\nset_option maxHeartbeats 16000000\nset_option maxRecDepth 100000\n\n";
 for(let off=0,j=0;off<S.length;off+=32,j++){
  const sn="source"+t+"_"+j, ix="indices"+t+"_"+j, ck="block"+t+"_"+j;
  blocks.push({sn,ix,ck});
  const rows=JSON.stringify(S.slice(off,off+32));
  const pairs="["+indices[t].slice(off,off+32).map(p=>"("+p.join(",")+")").join(",")+"]";
  text+="private def "+sn+" : List (List Nat) := "+rows+"\n";
  text+="private def "+ix+" : List (Nat × Nat) := "+pairs+"\n\n";
  text+="private theorem "+ck+" : stepCheck (tableFrame "+t+") "+sn+" prefixes"+nt+" = true :=\n";
  text+="  N228IndexedPrefixCertificate.sound (tableFrame "+t+") prefixes"+nt+"\n";
  text+="    "+sn+" "+ix+" (by decide +kernel)\n\n";
 }
 text+="theorem check"+t+" : stepCheck (tableFrame "+t+") prefixes"+t+" prefixes"+nt+" = true := by\n";
 text+="  have hsplit : prefixes"+t+" = "+blocks.map(x=>x.sn).join(" ++ ")+" := by rfl\n";
 text+="  rw [hsplit]\n";
 if(blocks.length===1)text+="  exact "+blocks[0].ck+"\n\n";
 else{
  let and="("+blocks[0].ck+")";
  for(let i=1;i<blocks.length;i++)and="(And.intro "+and+" "+blocks[i].ck+")";
  text+="  simpa only [stepCheck,List.all_append,Bool.and_eq_true] using\n    "+and+"\n\n";
 }
 text+="theorem step"+t+" (Q Z : List Nat) (hE : Accept (tableFrame "+t+") Q Z)\n";
 text+="    (hp : HasPrefix prefixes"+t+" Q) : HasPrefix prefixes"+nt+" Z :=\n";
 text+="  transfer (tableFrame "+t+") prefixes"+t+" prefixes"+nt+" Q Z (by decide)\n";
 text+="    (by decide) (by decide) check"+t+" hp hE\n\n";
 text+="#print axioms step"+t+"\nend N228RootPrefix173Third\n";
 return text;
}


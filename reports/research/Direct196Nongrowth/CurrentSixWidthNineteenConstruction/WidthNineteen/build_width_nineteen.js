
function build(P,I) {
 const ds=P.declaration(I.parent_source,"theorem actual196_current_six_width_eighteen");
 const da=P.declaration(I.parent_audit,"example");
 const directMark="theorem actual196_current_six_width_eighteen_direct";
 const directStart=I.parent_source.indexOf(directMark);
 const directEnd=I.parent_source.indexOf("\n#print axioms",directStart);
 if(directStart<0||directEnd<0)throw Error("direct theorem bounds");
 const direct=I.parent_source.slice(directStart,directEnd).trim()
   .replaceAll("actual196_current_six_width_eighteen","actual196_current_six_width_nineteen")
   .replaceAll("18 ≤ L","19 ≤ L");
 const opens=I.parent_source.slice(I.parent_source.indexOf("\nopen ")+1,I.parent_source.indexOf("set_option autoImplicit"));
 const module="P196.Direct196Nongrowth.ActualElevenCurrentSixWidthNineteen";
 const name="actual196_current_six_width_nineteen";
 const imports=[
  "P196.Direct196Nongrowth.ActualElevenCurrentSixWidthEighteen",
  "P196.Direct196Nongrowth.ActualElevenOlderThirdWidthFourteenCenter",
  "P196.Direct196Nongrowth.ActualElevenOlderThirdWidthFourteenForward",
  "P196.Direct196Nongrowth.ActualElevenOlderThirdGrowingCenterObstruction"
 ];
 const preamble=imports.map(x=>"import "+x).join("\n")+"\n\n/-!\nSOURCE_ONLY_UNCOMPILED.\nRetain the entire current-six width18 parent. At width18, the growing\nactual history has an odd-center obstruction. In the nongrowing history,\nthe same canonical M has center different from3 and12 by the backward\nsupplier, while the forward supplier requires3 or12. Separate supplier\nwitnesses are aligned by canonical_columns_agree at the actual time t-8.\nNo new public premise, direct word census, or new inverse graph is used.\n-/\nnamespace "+module+"\n"+opens+
  "set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n";
 const groups=ds.groups.map(x=>"    "+x).join("\n");
 const extra="r = 6 → columnSum d L 5 = 14 → 19 ≤ L";
 const source=preamble+"theorem "+name+"\n"+groups+" :\n    ("+ds.result+") ∧\n    ("+extra+") := by\n"+I.actual_proof+"\n"+direct+"\n\n#print axioms "+name+"\n#print axioms "+name+"_direct\nend "+module+"\n";
 const sd=P.declaration(source,"theorem "+name+"_direct");
 const audit="import "+module+"\n\n"+opens+"open "+module+"\nset_option autoImplicit false\nset_option maxRecDepth 100000\n\n"+
  "#check @"+module+"."+name+"\n#print "+module+"."+name+"\n#print axioms "+module+"."+name+"\n\n"+
  "example\n"+groups+" :\n    ("+da.result+") ∧\n    ("+extra+") :=\n  "+module+"."+name+" "+ds.args.join(" ")+"\n\n"+
  "#check @"+module+"."+name+"_direct\n#print "+module+"."+name+"_direct\n#print axioms "+module+"."+name+"_direct\n\n"+
  "example\n"+sd.groups.map(x=>"    "+x).join("\n")+" :\n    "+sd.result+" :=\n  "+module+"."+name+"_direct "+sd.args.join(" ")+"\n";
 return {module,source,audit,endpoint_names:[name,name+"_direct"],arguments:[ds.args,sd.args],imports};
}
return build(P,INPUT);

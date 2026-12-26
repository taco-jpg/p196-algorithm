function compareN12Composition(H,source,dependencies,priorTypes,apis){
 const checks=[],contracts=[],ck=(id,pass)=>checks.push({id,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function typeOf(text,name){const a=text.indexOf("theorem "+name+"\n"),b=text.indexOf(":= by",a);if(a<0||b<a)throw Error("theorem "+name);return text.slice(a,b);}
 const mainName="caps_phase20_low_twelve_n12_impossible",mainType=typeOf(source.text,mainName),words=["one","two","three","four","five","six","seven","eight","nine"],params="width rows hc b hb hw11 h20 hA hB hC hD h18 hN h21 h27 h36";
 ck("source_pin",eq(H.pin(source.text),source.pin));
 ck("one_main_public_theorem",[...source.text.matchAll(/^theorem /gm)].length===1);
 const names=[...mainType.matchAll(/\((width|rows|hc|b|hb|hw11|h20|hA|hB|hC|hD|h18|hN|h21|h27|h36) :/g)].map(m=>m[1]);
 ck("16_original_parameters",eq(names,["width","rows","hc","b","hb","hw11","h20","hA","hB","hC","hD","h18","hN","h21","h27","h36"]));
 const expectedImports=words.map(w=>"P196.W20ScalarT240.Terminal20TwelveTwelfth"+w[0].toUpperCase()+w.slice(1)+"Cut").concat("P196.W20ScalarT240.Terminal20TwelveFiveTwelfthProfile");
 ck("exact10_imports",eq([...source.text.matchAll(/^import (.+)$/gm)].map(m=>m[1]),expectedImports));
 for(let i=0;i<words.length;i++){
  const w=words[i],r=dependencies[w],name="caps_phase20_low_twelve_twelfth_not_"+w,t=typeOf(r.text,name),original=priorTypes.checks.find(x=>x.digit===i+1);
  ck("dependency_pin:"+w,eq(H.pin(r.text),r.pin));
  ck("full_original_type:"+w,t===original.type);
  const converted=t.replace(name,mainName).replace("(rows.getD (b+20) []).getD 11 0 ≠ "+(i+1)+" ","False ");
  ck("exact_main_premises:"+w,converted===mainType);
  const module="Terminal20TwelveTwelfth"+w[0].toUpperCase()+w.slice(1)+"Cut";
  ck("exact_actual_application:"+w,source.text.includes("have excluded"+(i+1)+" := "+module+"."+name+"\n    "+params+"\n"));
  contracts.push({digit:i+1,module:"P196.W20ScalarT240."+module,name,source:r.pin,full_type:t,type:H.pin(t),status:"SOURCE_ONLY_DEPENDENCY_NATIVE_STATUS_SEPARATE"});
 }
 const forced=apis.find(x=>x.name==="caps_phase20_low_twelve_five_one_forced"),width=apis.find(x=>x.name==="caps_phase20_low_twelve_five_width_twelve"),profile=apis.find(x=>x.name==="caps_phase20_low_twelve_five_twelfth");
 ck("forced_actual_application",source.text.includes("Terminal20TwelveFiveOneForced."+forced.name+"\n    "+params));
 ck("forced_coordinate",source.text.includes("have hV5 : (rows.getD (b+21) []).getD 9 0=5 := congrArg Prod.fst origin"));
 ck("width_internal",source.text.includes("Terminal20TwelveWidthTwelve."+width.name+"\n    width rows hc b hb hw11 h20 hA hB hC hD h18 hN h21 hV5"));
 ck("profile_actual_application",source.text.includes("Terminal20TwelveFiveTwelfthProfile."+profile.name+"\n    width rows hc b hb hw12 h20 hA hB hC hD h18 hN h21 hV5"));
 ck("profile_same_target_range",profile.full_type.includes("1≤(rows.getD (b+20) []).getD 11 0 ∧\n    (rows.getD (b+20) []).getD 11 0≤9 ∧"));
 ck("range_exact_projections",source.text.includes("have lower := profile.1\n  have upper := profile.2.1"));
 ck("contradiction_after_all_nine",source.text.includes("have excluded9")&&source.text.includes("\n  omega\n\n#print axioms "+mainName));
 ck("no_axiom_or_escape",!/\b(?:sorry|admit|axiom|native_decide|unsafe|implemented_by)\b/.test(source.text.replace(/--[^\n]*/g,"")));
 ck("no_strengthened_width",mainType.includes("(hw11 : 11 ≤ width)")&&!mainType.includes("12 ≤ width")&&!mainType.includes("14≤width"));
 return{schema:"p196-original-n12-composition-independent-source-api-comparison-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY":"FAIL",checks,source:source.pin,main:{name:mainName,full_type:mainType,type:H.pin(mainType),full_source:source.text},nine_called_contracts:contracts,other_called_contracts:[forced,width,profile],qualification:"Full new composition and exact nine original-hypothesis interfaces only. Existing branch source peers are reused; this does not duplicate their finite proof reviews. No subject invocation, proof replay, census or artifact read. The composition remains NOT_INVOKED and is not a P196 resolution."};
}

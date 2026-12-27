return function buildResidualThirdColumnSeven(i){
 const {U,X}=new Function(i.helper_code+"return {U,X};")();
 const ps=X.signature(i.parent_source,"actual196_older_third_seventh_exclusion");
 const pa=X.signature(i.parent_audit,"",true);
 const map={x:"(columnSum x T)",w:"(columnSum w Q)",v:"(columnSum v R)",s:"(columnSum s P)",m:"(columnSum m N)",P:"T",Q:"Q"};
 const actualResult=X.subst(i.generic_result,map);
 const surviving=X.parseLiteral(i.parent_source,"survivingPairs");
 const survivingLit="["+surviving.map(p=>"("+JSON.stringify(p[0])+","+JSON.stringify(p[1])+")").join(",")+"]";
 function add(r,audit){
   const last=X.split(X.strip(r),"∧").at(-1);
   const needle="                    "+(audit?survivingLit:"survivingPairs");
   if(last.split(needle).length!==2)throw Error("Final SAME-X membership not unique");
   return last.replace(needle,needle+" ∧\n                  (wordPrefix (columnSum w Q) 6 = [1,6,8,5,6,14] →\n                    "+actualResult+")");
 }
 const gs=i.generic_prelude+i.generic_header+i.generic_proof;
 const as=i.actual_prefix+"theorem actual196_older_third_column_seven"+ps.binders+":\n    ("+ps.result+") ∧\n    "+add(ps.result,false)+i.actual_proof;
 const gq="P196.Direct196Nongrowth.ResidualThirdColumnSeven.residual_third_column_seven";
 const ga="import P196.Direct196Nongrowth.ResidualThirdColumnSeven\n\nset_option autoImplicit false\nopen DecimalDigits FoldedDecimal Lychrel196\nopen OverflowCarryNormalization CarryHistory DecimalZeroGap\n\n"+i.generic_header.replace("theorem residual_third_column_seven","example")+" := by\n  exact "+gq+"\n    x w v s m P Q hx hw hv hs hroom hwidth hxg hwng hvng hsng\n    hxw hwv hvs hsm hwp hvp hsp hm5 hxlast\n\n#print axioms "+gq+"\n";
 const opens=i.parent_audit.split("\n").filter(l=>l.startsWith("open ")||l.startsWith("set_option ")).join("\n");
 const aq="P196.Direct196Nongrowth.ActualElevenOlderThirdColumnSeven.actual196_older_third_column_seven";
 const aa="import P196.Direct196Nongrowth.ActualElevenOlderThirdColumnSeven\n"+opens+"\nopen P196.Direct196Nongrowth.ActualElevenOlderThirdColumnSeven\n\n#check @"+aq+"\n#print "+aq+"\n#print axioms "+aq+"\n\nexample"+pa.binders+":\n    ("+pa.result+") ∧\n    "+add(pa.result,true)+" := by\n  exact "+aq+"\n    t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent\n";
 const modules=[["P196.Direct196Nongrowth.ResidualThirdColumnSeven","residual_third_column_seven",gs,ga],["P196.Direct196Nongrowth.ActualElevenOlderThirdColumnSeven","actual196_older_third_column_seven",as,aa]];
 const endpoints={schema:"p196-residual-third-column7-endpoints-v1",status:"SOURCE_ONLY_UNCOMPILED_AUTHOR_DATA_NOT_PEER",full_endpoints:2,public_arguments:[26,24],modules:modules.map(([module,name,source,audit])=>({module,endpoint:name,arguments:U.args(X.signature(source,name).header,name),complete_public_header:X.signature(source,name).header,complete_literal_audit:X.signature(audit,"",true).header,source:U.pin(source),audit:U.pin(audit)})),whole_actual24_parent_retained:true,same_X_W_V_S_M:true,both_F5_retained:true,globally_free_M_back6:true,group_guard:[1,6,8,5,6,14],M6_zero_retained:true,no_global_group_elimination:true,no_graph_expansion:true,native:0,dependencies:i.dependencies};
 return{generic_source:gs,generic_audit:ga,actual_source:as,actual_audit:aa,endpoints:JSON.stringify(endpoints,null,2)+"\n"};
};
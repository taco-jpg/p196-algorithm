"use strict";
function build(input){
 const H=new Function(input.hash_helper+";return {utf8,sha256,gitBlob};")(),P=new Function(input.parser+";return {decl};")();
 const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
 const helpers=input.helper_names.map(n=>input.helpers[n]).join("\n");
 const source="import P196.Foundations.LychrelDigitSums\nimport P196.Direct196Nongrowth.GroupThreeHighOlderFollowing\n\n"+
 "/-!\nSOURCE_ONLY_UNCOMPILED. Analytic SAME-row adjacent-column refinement of the four retained high exits. The original27 caller fields are unchanged; no tail, guard, selected witness or actual196 premise is added. The separately reviewed full14 supplier is reused for the F7=16 positive bound. Root's frozen DATA is provenance only and is not executed by this build.\n-/\n"+
 "set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n"+
 "open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\nnamespace "+input.module+"\n\n"+
 helpers+"\n"+input.header+" := "+input.proof+"\n\n#print axioms high_matched_adjacent_following_restrictions\nend "+input.module+"\n";
 const d=P.decl(source,"theorem high_matched_adjacent_following_restrictions"),fq=input.module+".high_matched_adjacent_following_restrictions";
 const audit="import "+input.module+"\n\nset_option autoImplicit false\nopen DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n\n"+
 d.header.replace("theorem high_matched_adjacent_following_restrictions","example")+" := by\n  exact "+fq+" "+d.names.join(" ")+"\n\n#print axioms "+fq+"\n";
 const endpoints={schema:"p196-high-matched-following-endpoints-v1",status:"SOURCE_ONLY_UNCOMPILED",module:input.module,full_endpoints:1,arguments:[d.names.length],endpoint:fq,argument_names:d.names,header:d.header,complete_type:"∀ "+d.domain+", "+d.result,source:pin(source),audit:pin(audit),statement_origin:input.statement.pin,full14_dependency:input.dependencies.old14_source.pin,full14_peer:input.old14_peer,native_stages:0};
 const ledger={schema:"p196-high-matched-following-ledger-v1",caller_arguments:d.names.length,common:["lowM8=backM7","K8+backM7=outputM8+3+backM8<=13","K8>=9","J8=9 or J8<=7","1<=C8<=16"],adjacent_lower_bounds:[{K8:10,M8:[7,16],K9_min:6},{K8:11,M8:[8,17],K9_min:7}],cases:[
 {F7:14,F8_min:8,mechanism:"AssumingF8<=7 gives C8=1,J8=0,K8=10. Actual column9 forces K9=J9=9,C9=18,B9>=16,then F8=8."},
 {F7:15,F8:[0,4,"at least6"],mechanism:"The only small residual has K8=11,J8=2,C8=5or6. The first givesF8=4; the second contradicts SAME reflectedB9."},
 {F7:16,F8_min:1,mechanism:"Literal reviewed full14 public supplier."},
 {F7:17,F8:[0,1],one_ports:{M7:3,M8:9,M9:9,K8:13,K9:9,J8:7,J9:0,C8:15,C9_max:1,B8:10,B9_max:4},mechanism:"NonzeroF8 forcesK8=13,then matched actualM and column9 force all recorded ports."}],
 exact_maps_at:[8,9],no_added_premise:true,data_not_reexecuted:input.root_data,native_stages:0};
 const note=["# Matched high exits at adjacent columns","",
 "The public theorem keeps Root's exact27 inputs. All widths,maps,clocks,low/reflected inlets and matchedM7 relation remain explicit.",
 "The new proof uses actual columns8 and9. It gives F7=14 => F8>=8; F7=15 => F8=0or4or>=6; F7=16 => F8>=1; and F7=17 => F8=0or the exact F8=1/M7,8,9=3,9,9/K8,9=13,9/J8,9=7,0/C8=15,C9<=1/B8=10,B9<=4.",
 "The earlier full14 source remains a source-reviewed dependency; its exact public theorem supplies the F16 arm. No supplier is labelled newly admitted or recompiled.",
 "The four small private helpers are literal Foundation consequences copied from the frozen source2907. Root's preliminary statement/analytic argument and DATA locators are preserved in complete inputs; no old producer or Root adjacent table was executed.",
 "The actual24 attachment remains Support's separate task. No additional caller assumption, selected witness or symmetric realization is inferred here.",
 "Status: SOURCE_ONLY_UNCOMPILED; no native/host/original/ref action.",""].join("\n");
 const out={source:{raw:source,pin:pin(source)},audit:{raw:audit,pin:pin(audit)},endpoints:{raw:JSON.stringify(endpoints,null,2)+"\n"},ledger:{raw:JSON.stringify(ledger,null,2)+"\n"},note:{raw:note}};
 for(const x of Object.values(out))if(!x.pin)x.pin=pin(x.raw);return out;
}
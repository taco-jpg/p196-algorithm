function deriveNative37ObserverSource(prior,plan,H){
 let s=prior.raw;const edits=[];
 for(const[before,after]of [["Native36","Native37"],["native36","native37"],["NATIVE36","NATIVE37"]]){
  let from=0;for(;;){const at=s.indexOf(before,from);if(at<0)break;if(/\d/.test(s[at+before.length]||"")){from=at+before.length;continue;}edits.push({label:"Fresh route excluding subsequent digits",at_utf16:at,before,after});s=s.slice(0,at)+after+s.slice(at+before.length);from=at+after.length;}
 }
 const before=s.match(/^const EXPECTED_PLAN=.+$/m)?.[0],after="const EXPECTED_PLAN="+JSON.stringify(plan.pin)+";";
 if(!before||s.indexOf(before)!==s.lastIndexOf(before))throw Error("Unique immutable plan binding");
 const at=s.indexOf(before);edits.push({label:"Exact unbound immutable plan",at_utf16:at,before,after});s=s.slice(0,at)+after+s.slice(at+before.length);
 let reverse=s;for(const e of [...edits].reverse()){if(reverse.slice(e.at_utf16,e.at_utf16+e.after.length)!==e.after)throw Error("Observer inverse slice");reverse=reverse.slice(0,e.at_utf16)+e.before+reverse.slice(e.at_utf16+e.after.length);}if(reverse!==prior.raw)throw Error("Whole observer inverse");
 const protocol=x=>x.split("\n").filter(l=>l.includes('const suffix="/native'));
 if(!H.equal(protocol(s),protocol(prior.raw))||protocol(s).length!==1||!protocol(s)[0].includes("native311-runtime-"))throw Error("Literal numeric native311 runtime");
 new Function(s);
 return{source:s,inverse:{schema:"P196_NATIVE37_WHOLE_OBSERVER_PREPARATION_INVERSE_V1",before:prior.pin,after:H.textPin(s),before_utf8:prior.raw,after_utf8:s,ordered_edits:edits,forward_exact:true,inverse_exact:true},scope:"Fresh namespace and exact immutable plan pin only. All command, byte, source/type, object, axiom and complete-partition predicates remain literal.",execution:{observer:0,native:0,source:0,type:0,provider:0,original_endpoints:0,publisher:0,refs:0}};
}

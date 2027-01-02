/* Pure source derivation. The observer entry is never invoked here. */
function deriveNative34Observer(d,H){
 const old=d.prior_observer.raw,plan=d.plan;
 if(!H.equal(H.textPin(old),d.prior_observer.pin)||!H.equal(H.textPin(plan.raw),plan.pin))throw Error("Whole source/plan pins");
 const oldLine="const EXPECTED_PLAN="+JSON.stringify(d.prior_plan.pin)+";";
 if(old.split(oldLine).length!==2)throw Error("Unique original plan pin");
 let source=old;const edits=[];
 function replaceAt(at,before,after,label){if(source.slice(at,at+before.length)!==before)throw Error(label);source=source.slice(0,at)+after+source.slice(at+before.length);edits.push({label,at_utf16:at,before,after});}
 replaceAt(source.indexOf(oldLine),oldLine,"const EXPECTED_PLAN="+JSON.stringify(plan.pin)+";","Exact immutable current plan pin");
 for(const [before,after] of [["Native32","Native34"],["NATIVE32","NATIVE34"],["native32","native34"]]){
  let start=0;for(;;){const at=source.indexOf(before,start);if(at<0)break;if(/\d/.test(source[at+before.length]||"")){start=at+before.length;continue;}replaceAt(at,before,after,"Bounded current observer namespace excluding numeric continuations");start=at+after.length;}
 }
 let rebuilt=old;for(const e of edits){if(rebuilt.slice(e.at_utf16,e.at_utf16+e.before.length)!==e.before)throw Error("Forward region");rebuilt=rebuilt.slice(0,e.at_utf16)+e.after+rebuilt.slice(e.at_utf16+e.before.length);}
 let reversed=source;for(const e of [...edits].reverse()){if(reversed.slice(e.at_utf16,e.at_utf16+e.after.length)!==e.after)throw Error("Reverse region");reversed=reversed.slice(0,e.at_utf16)+e.before+reversed.slice(e.at_utf16+e.after.length);}
 if(rebuilt!==source||reversed!==old)throw Error("Complete inverse");
 const runtime=src=>src.split("\n").filter(line=>line.includes("const suffix="));
 if(!H.equal(runtime(source),runtime(old))||runtime(source).length!==1||!runtime(source)[0].includes('"/native311-runtime-"'))throw Error("Executable numeric runtime prefix must remain exact");
 return {source,inverse:{schema:"P196_NATIVE34_OBSERVER_SOURCE_WHOLE_INVERSE_V1",before:d.prior_observer.pin,after:H.textPin(source),before_utf8:old,after_utf8:source,ordered_edits:edits,forward_exact:true,inverse_exact:true,scope:"Only current observer namespace and exact plan pin. All proof/source/type/object/axiom/partition gates are byte-literal after those substitutions."}};
}
